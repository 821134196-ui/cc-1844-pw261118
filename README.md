# Lineage：两份样本谱系的合并无环判定与证书核验

用 **Coq 8.16.1** 建模两个相互独立的样本谱系系统 `SysA` / `SysB`：每个系统内部的
**谱系边（`L` / `KindLin`）子图各自无环**；但合并后的有向多重图还包含跨系统的
**样本别名边（`X` / `KindAlias`）**，别名可能把两条本来无环的谱系链接成环。
本交付提供：

1. **可执行判定程序** `bin/lineage`（由 Coq 定义提取 + 紧凑原生 I/O 驱动链接而成），
   对任意 `.lyn` 图给出 `CYCLE`（退出码 2）或 `TOPO`（退出码 0）；
2. **证书生产与独立核验**：判定同时产出机器可读证书 `.lyncert`；二进制的
   `verify` 命令调用的是带可靠性证明的同一个提取检查器 `Lineage_core.verify_cert`，
   接受时输出 `RESULT ACCEPT`，拒绝时输出 `RESULT REJECT`（退出码 2），
   证书/图格式错误退出码 1；
3. **成功路径的机器证明**：`verify_cert_sound` 等三个定理证明
   “检查器接受 ⇒ 环证据真实存在 / 每个输出样本都追溯到无环的原记录”，
   `Print Assumptions` 对三个定理均报告 **`Closed under the global context`**
   （无公理、无 `Admitted`、无未解析参数，见 `build/demo_audit.txt`）；
4. **失败路径的独立可核对环**：环证书是有序边 id 闭游走，报告逐边给出
   `WALK <i> EID <eid> <L|X>@<A|B> <src> -> <dst>` 与四类来源计数
   `PROVENANCE_COUNTS LA=.. XA=.. LB=.. XB=..`，两个系统的别名来源完整保留；
5. **规模与内存**：100,000 条边下，四次被测进程的峰值 RSS 最大
   **84,352 KB ≈ 82.4 MiB**（门禁 `ru_maxrss ≤ 131072 KB = 128 MiB`），
   判定/核验墙钟均在 ~4 s 以内；
6. **强制形状全部覆盖**：别名自环 `examples/self_loop.lyn`
   （`X A 7 7` → 长度 1 的环 `CYCLE 0`）与跨表混合环
   `examples/cross_table.lyn`（`L A` / `X A` / `L B` / `X B` 四边闭游走）
   均被检出、出证并通过 Coq 检查器与独立 Python 3.11 oracle 双重复核；
   另有 9 组篡改/畸形测试与 89 项端到端验收全部通过。

一键验收（本机无 GNU `make`，故提供等价 shell 入口；标准环境也可用 `make`）：

```bash
bash tools/build.sh test     # 从零编译 Coq 链 + 提取 + 链接，然后运行 89 项验收
# 或： make test
```

最终一次验收运行（`bash tools/build.sh clean && bash tools/build.sh build`
后直接运行 `python3 -I -u tools/test_all.py`，产物记录于
`build/testwork/summary.txt`）：

```
TOTAL: 89 passed, 0 failed, suite wall 10.0s
ALL CHECKS PASSED
  decide:big_cross_100k   RSS= 75.95 MiB (77772 KB)  wall=1.60s
  verify:big_cross_100k   RSS= 25.38 MiB (25984 KB)  wall=0.24s
  decide:big_dag_100k     RSS= 82.38 MiB (84352 KB)  wall=3.39s
  verify:big_dag_100k     RSS= 67.78 MiB (69404 KB)  wall=1.57s
  worst RSS = 84352 KB = 82.38 MiB (limit 131072 KB = 128 MiB)
```

---

## 1. 数据模型与判定语义（`coq/Model.v`）

- `Id := nat`：样本 id（非负整数）。
- `Sys := SysA | SysB`：来源系统。
- `Kind := KindLin | KindAlias`：边种类。
  - `L`（`KindLin`）：系统内部的谱系/衍生边；
  - `X`（`KindAlias`）：跨记录的样本别名边（同一物理样本的不同谱系记录之间的等价桥）。
- `Edge := { eid : nat; src dst : Id; esys : Sys; ekind : Kind }`；
  `Graph := list Edge`（有向多重图，允许同端点多边与自环）。
- `eid` 是**边行的序数**：从 0 开始，只对实际边行递增；注释行、空行、
  `@lineage-merge/1` 头行不占号。物理行号从 1 开始（LF 分行，文件末尾 LF
  产生的空段也与 Coq `collect_lines` 一致）。

判定分两层：

- **每系统原记录无环**：`lin_graph g SysA` / `lin_graph g SysB` 只保留该系统的
  `L` 边，各自必须存在合法 Kahn 拓扑序（`tA` / `tB`）。
- **合并图可经别名成环**：检查对象是包含全部 `L`/`X`、两个系统的合并图 `g`。
  - 若合并图有环 → 产出 `CertCycle`：一个有序 `eid` 列表，检查器逐条核验
    边存在、首尾相接的邻接关系与闭合性；环上的每条边都带 `A/B` 与 `L/X` 标签。
  - 若合并图无环且三张拓扑序（合并 `t`、A 的 `tA`、B 的 `tB`）都合法，
    并且每个拓扑节点都有一条 `Origin` 见证（`{node, sys, kind, eid}` 四元组
    与图中某条真实边的端点/系统/种类/eid 完全一致）→ 产出 `CertTopo`。
    这正是“输出的每个样本都能追溯到无环的原记录”的证书化表述：
    合并 rank 严格递增保证合并 DAG 无环，`tA`/`tB` 保证两个原系统的
    Lin 子图各自无环，origin 见证把每个样本锚定到真实边。

关键直觉：**两个系统各自的 Lin 子图无环，并不保证合并图无环**。
`examples/cross_table.lyn` 中 A 的 `L A 0→1` 链与 B 的 `L B 2→3` 链各自无环，
但两条别名边 `X A 1→2`、`X B 3→0` 把它们缝合成
`0 --L/A--> 1 --X/A--> 2 --L/B--> 3 --X/B--> 0` 的四环。

## 2. 目录结构

```
coq/
  Model.v      类型：Id/Sys/Kind/Edge/Graph/Origin/AcyclicCert/Cert
  Util.v       十进制 nat 解析/渲染、字符常量、tail-rec 数字工具
  Maps.v        certified AVL 有限映射（FMapAVL.Make(Nat_as_OT)）
  Parse.v      .lyn 图解析器与 .lyncert 证书解析器（结构化行号错误）
  Check.v      证书检查器 + 全部可靠性/无环性证明（638 行，信任核心）
  Produce.v    AVL 地图 + 尾递归 Kahn + 环回溯 + origin 映射的生产者；
               每个候选证书都先过 verify_cert
  Emit.v       规范证书文本与人类可读报告（尾递归/逆累加，线性）
  RefDecide.v  同一 Coq 开发内的朴素参考判定（重复扫描 Kahn + 贪心游走）
  Main.v       lyn_decide / lyn_verify / lyn_refdecide / lyn_selftest / help
  Demo.v       vm_compute 正反例目标 + 三个定理的 Print Assumptions 审计
  Extract.v    提取指令与 Extraction 入口（写出 build/lineage_core.ml/.mli）
src/
  driver.ml    OCaml CLI：紧凑字节解析/证书流式序列化/argv/退出码；
               调用提取的 Lineage_core.produce / verify_cert / report_*
tools/
  test_all.py      89 项端到端验收（含 fork+wait4 RSS 门禁、篡改、oracle）
  lineage_ref.py   独立 Python 3.11 标准库 oracle（decide/verify）
  gen_fixtures.py  确定性生成两个 100k 边夹具
  build.sh         无 make 环境下的等价构建/测试/审计/清理入口
examples/      self_loop.lyn / cross_table.lyn / acyclic_ok.lyn（强制形状）
Makefile       标准 make 入口（coq / extract / link / test / audit / clean）
```

构建产物（`build/`、`bin/`、Coq `*.vo/.glob/.aux`、`src/*.cm*` 等）均已在
`.gitignore` 中，可用 `bash tools/build.sh clean` 或 `make clean` 删除。

## 3. 构建

环境：Coq 8.16.1（`coqc`）、OCaml 4.13.1（`ocamlopt`，仅用标准库）、
Python 3.11（仅验收/oracle/生成器）。无第三方 OCaml/Coq 依赖、无网络依赖。

```bash
# 方式 A：本容器已验证（无 make）
bash tools/build.sh          # 编译 Coq 链 -> 提取 -> 链接 bin/lineage
bash tools/build.sh test     # 上述构建 + 运行 89 项验收
bash tools/build.sh audit    # 重新编译 Demo.v 并断言 3 个 Closed 审计

# 方式 B：标准环境
make            # = coq 链 + 提取 + ocamlopt 链接
make test
make audit
make clean
```

手工等价命令（排查用）：

```bash
for f in Util Model Maps Parse Check Produce Emit RefDecide Main Demo Extract; do
  coqc -q -R coq Lineage coq/$f.v
done
ocamlopt -c -I build build/lineage_core.mli
ocamlopt -O2 -o bin/lineage -I build build/lineage_core.ml src/driver.ml
```

提取配置（`coq/Extract.v`）把 Coq `nat` 映射为 OCaml `int`、`ascii` 映射为
`char`、Coq `string`/`list ascii` 映射为 `char list`，并把
`List.rev/app/map/filter/length` 替换为观察等价的尾递归/标准库实现
（详见第 7 节）。**这些只是表示层指令，Coq 定义、检查器与证明一字未改。**

## 4. 输入与证书格式

### 4.1 图文件 `.lyn`

```
# 以 # 开头的注释行（首个 token 首字符为 # 即注释）
@lineage-merge/1            # 可选的格式头，跳过
L A 0 1                     # <L|X> <A|B> <src: 非负十进制> <dst: 非负十进制>
X A 1 2
```

- 空白 = 空格 / Tab(9) / CR(13)；连续空白分隔；行首尾空白允许。
- 严格十进制：非空且每个字符都是 `0-9`（与 `Util.parse_nat` 一致）。
- 错误均为带物理行号的结构化错误，例如
  `LYN PARSE ERROR\nLINE 2\nMESSAGE edge tag must be L (lineage) or X (alias)\n`，
  `decide` 遇到图解析错误退出码 **1**。

### 4.2 证书文件 `.lyncert`（生产器实际写出的规范字节）

环证书（`examples/cross_table` 的真实产物）：

```
LYNCERT/1
KIND CYCLE
CYCLE 3 0 1 2
END
```

- 头部必须恰好是单 token `LYNCERT/1`；第二行必须恰好是 `KIND TOPO|CYCLE`。
- CYCLE 体可有一行或多行 `CYCLE <eid...>`（多行间按文件顺序拼接），
  至少一个步 id，然后 `END`；步序列是**边 id 的有序闭游走**（生产器对
  cross_table 给出的旋转起点是 `3`，故为 `3 0 1 2`，与 `0 1 2 3` 是同一环）。

TOPO 证书（`examples/acyclic_ok` 的真实产物）：

```
LYNCERT/1
KIND TOPO
TOPO 0 1 2 3 4 5 6
SYS_A 0 1 2
SYS_B 3 4 5
ORIGIN 0 A L 0 1 A L 0 2 A L 1 3 A X 2 4 B L 3 5 B L 4 6 B X 5
END
```

- `TOPO` = 合并图全部节点的严格 rank 序；`SYS_A`/`SYS_B` = 两个系统各自
  `L` 子图的拓扑序；
- `ORIGIN` 是**单行**上的若干四元组 `node A|B L|X eid`，每组恰好 4 token；
- 缺少 `END`、组元数不对、nat 非法、未知行/标签等都会产生
  `LYN CERTIFICATE PARSE ERROR`（退出码 1）。格式良好但内容为假的证书
  由 `verify_cert` 判定为 false，输出 `RESULT REJECT`，退出码 **2**。

驱动的原生解析器（`src/driver.ml`）逐字镜像 `coq/Parse.v` 的分行、空白、
行号、错误优先级与累积方向，构造的是同一个 `Lineage_core.cert` 类型；
验收套件用 9 组篡改（缺失 eid、邻接破坏、rank 交换、origin 标签翻转、
证书/图错配、垃圾文本、缺 END、畸形图、缺文件）验证了这一边界。

## 5. 命令与退出码

```bash
# 判定并写证书（--cert-out/-o 可选；缺省按图路径推导 <name>.<kind>.lyncert）
bin/lineage decide examples/cross_table.lyn --cert-out /tmp/cross.lyncert
#    stdout 含报告与 CERTIFICATE_WRITTEN <path>；退出码 2=CYCLE，0=TOPO，1=错误

# 用提取的 Coq 检查器核验证书
bin/lineage verify examples/cross_table.lyn /tmp/cross.lyncert
#   接受: 退出码 0，stdout 含 RESULT ACCEPT 与 KIND CYCLE STEPS <n>
#         或 KIND TOPO NODES <n>
#   拒绝: 退出码 2，RESULT REJECT
#   解析/IO 错误: 退出码 1（图/证书解析横幅在 stdout；
#                缺文件等 Sys_error 在 stderr 打印 LYN DRIVER ERROR）

bin/lineage selftest       # 三个内置夹具走完整 Coq 文本往返，打印固定标记
bin/lineage refdecide <g>  # Coq 内朴素参考实现的独立答案（小图）
bin/lineage help
```

cross_table 的判定报告关键行：

```
RESULT CYCLE
INPUT_EDGES 4
CYCLE_LENGTH 4
CYCLE_STEPS 3 0 1 2
PROVENANCE_COUNTS LA=1 XA=1 LB=1 XB=1
WALK_BEGIN
WALK 0 EID 3 X@B 3 -> 0
WALK 1 EID 0 L@A 0 -> 1
WALK 2 EID 1 X@A 1 -> 2
WALK 3 EID 2 L@B 2 -> 3
WALK_END
```

100k 环只打印首尾各 3 条游走样本与计数（完整 100k 步在证书与
`CYCLE_STEPS` 行中），计数为 `LA=49999 XA=1 LB=49999 XB=1`
（A 系统 49,999 条 L 链边 + 1 条 X 闭合边；B 系统对称）。

## 6. 正确性证明与信任链（`coq/Check.v`）

检查器是一组可计算布尔函数，证明把“检查通过”提升为语义结论：

| 定理 | 结论 |
|---|---|
| `check_cycle_sound` / `check_cycle_has_cycle` | `check_cycle g c = true` ⇒ `GraphHasCycle g`：步序列是图中真实存在的有序闭游走（每个 eid 可查、相邻端点衔接、末步回到起点），边标签保留 A/B 与 L/X 来源 |
| `check_topo_sound` / `check_topo_no_cycle` | `check_topo g t = true` ⇒ `TopoValid g t`：`t` 恰为全部端点集合，且每条边满足 `rank(src) < rank(dst)`，故图无环 |
| `check_origins_sound` | 每个 `Origin` 四元组都与 `edge_map g` 中的真实边一致（节点确为该边端点、sys/kind/eid 全匹配），且 `t` 中每个节点都被至少一个 origin 覆盖 ⇒ `Traceable g c` |
| `check_acyclic_cert_sound` | `check_acyclic_cert g c = true` ⇒ `DeliveryOK g c`（合并 topo + A/B 各自 Lin topo + 全部 origin 见证） |
| `verify_cert_sound` | `verify_cert g cert = true` ⇒ `match cert with CertCycle _ => GraphHasCycle g | CertTopo c => DeliveryOK g c` |

`coq/Demo.v` 还用 `vm_compute; reflexivity` 固定了强制形状的正例、
篡改反例（缺 eid、错误邻接、rank 交换）以及 `produce` 在 Coq VM 内
自产自验的目标；`Print Assumptions` 审计（`build/demo_audit.txt`）：

```
verify_cert_sound
     : forall (g : Graph) (cert : Cert), verify_cert g cert = true ->
       match cert with
       | CertCycle _ => GraphHasCycle g
       | CertTopo c => DeliveryOK g c
       end
check_cycle_has_cycle : forall (g : Graph) (c : CycleCert),
                        check_cycle g c = true -> GraphHasCycle g
check_acyclic_cert_sound : forall (g : Graph) (c : AcyclicCert),
                           check_acyclic_cert g c = true -> DeliveryOK g c
Closed under the global context
Closed under the global context
Closed under the global context
```

即三个定理不依赖任何公理或 `Admitted`。验收套件每次运行的
`bin/lineage selftest` 还会在提取产物里重跑
“Coq 解析 → `produce` → Coq 发射证书 → Coq 解析回证书 → `verify_cert`”
的完整闭环并核对三个固定标记。

**二进制中的核验引擎就是上述提取器本身**：`src/driver.ml` 的 `verify`
子命令把字节解析成 `Lineage_core.cert` 后直接调用
`Lineage_core.verify_cert`（`decide` 调用 `Lineage_core.produce`，
而 `produce` 对每个候选证书内部也先调用同一个 `verify_cert`，
失败则返回 `PR_Error`）。驱动解析器是与文件读取同级的未证明 I/O 边界；
其正确性由三方面交叉保证：逐字镜像 `Parse.v` 语法、89 项验收中的
全部正/反例、以及独立 Python oracle 对同一批图与证书的判定一致。

独立 oracle（`tools/lineage_ref.py`，仅用 Python 3.11 标准库，
验收以 `python3 -I` 隔离模式运行）独立实现 Kahn 与环提取/证书核验，
例如对交付的 100k 证书输出
`PYREF VERIFY ACCEPT CYCLE steps=100000 LA=49999 XA=1 LB=49999 XB=1`
与 `PYREF VERIFY ACCEPT TOPO nodes=100001 origins=100001`。
此外 `bin/lineage refdecide` 提供 Coq 开发内部的第二套朴素参考实现，
在三个小例子上与优化生产者和 Python oracle 三方一致
（cross_table 均得到有序步 `0 1 2 3`；生产者证书的旋转 `3 0 1 2`
是同一闭游走的不同起点）。

## 7. 十万边 / 128 MiB 的工程处理

规模夹具由 `tools/gen_fixtures.py` 确定性生成（各恰好 100,000 条边）：

- `big_cross_100k.lyn`：A 系统 49,999 条 `L` 链边 + 1 条 `X` 闭合边，
  B 系统对称；合并环长度 100,000。
- `big_dag_100k.lyn`：100,000 条边的跨系统 DAG，100,001 个节点
  （`SYS_A_NODES=50001`、`SYS_B_NODES=50000`），100,001 个 origin 见证，
  合并拓扑序恰为 `0..100000`。

内存测量与验收门禁同法：父进程 `fork()` 后 `wait4` 子进程，读取
`rusage.ru_maxrss`（Linux 上单位 KB），阈值 `131072`。套件
`tools/test_all.py` 的 `run_measured` 对 decide 与 verify 各测一次，
任何一次超限即失败。最终数据（`build/testwork/summary.txt`，最后一次
完整验收运行；不同机器/运行有 ±1 MB 级抖动）：

| 进程 | 退出码 | ru_maxrss (KB) | MiB | 墙钟 (s) |
|---|---|---:|---:|---:|
| `decide big_cross_100k` | 2 | 77,772 | 75.95 | 1.60 |
| `verify big_cross_100k` | 0 | 25,984 | 25.38 | 0.24 |
| `decide big_dag_100k` | 0 | 84,352 | 82.38 | 3.39 |
| `verify big_dag_100k` | 0 | 69,404 | 67.78 | 1.57 |

相对 128 MiB 门禁最小余量约 45.6 MiB。两个关键缺陷在交付过程中被定位并修复：

1. **提取列表原语的二次复杂度**：Coq `List.rev` 的朴素提取是
   `rev l' ++ [x]`（二次），`List.app` 复制首参，`map/filter/length`
   非尾递归。10k 证书解析曾耗时数十秒。`coq/Extract.v` 用提取指令把它们
   替换为 `List.rev` / `List.rev_append` / 尾递归实现
   （观察等价，不改 Coq 定义）；修复后 100k 环全链路约 1.5 s。
2. **检查器内集合重复构造（O(N² log N)）**：原 `Check.check_origins`
   在覆盖扫描的每个节点谓词里都重新
   `node_set_map (List.map o_node os)` 构建 AVL 集合，100k DAG 的
   TOPO 核验会无限期挂起（分阶段 profiler 定位到进入 `check_origins`
   后被杀）。修复为把 `edge_map g` 与 origin 节点集合 `let` 绑定一次
   （语义定义完全相同，声音性证明仅需 `simpl in H` 展开 let）；
   修复后独立分阶段计时：`check_origins` 0.28 s、整个
   `verify_cert TOPO` 1.35 s。

内存边界方面，Coq `string` 提取为 `char list`，每个 cons 单元 24 B：
2.76 MB 的 TOPO 证书若走纯 char-text 边界，仅原始字符表与逐行反转副本
就各约 64 MiB，叠加图文本与检查器地图必然突破 128 MiB（实测环证书的
char-text verify 已达 132,848 KB，略超门禁）。因此 `src/driver.ml`
在 CLI 边界用 OCaml 原生 `string` 字节扫描，直接构造紧凑的
`edge`/`origin` 记录与 `int list`（100k 边的图约 7 MB、TOPO 证书结构
约 11 MB），证书文件用带缓冲的 `out_channel` 流式序列化（不构造整份
字符表）；**受证明的检查器仍原样运行在同一批结构上**。

## 8. 验收套件映射（`tools/test_all.py`，89 项）

| 组 | 项数 | 内容 |
|---|---:|---|
| 1. 内置 Coq 往返 selftest | 5 | 二进制存在；`selftest` 退出 0；四个固定标记（self_loop steps=1、cross_table steps=4、acyclic_ok TOPO nodes=7 origins=7、SELFTEST DONE） |
| 2. 三个发货示例 | 39 | 每例：decide 退出码/报告标记/证书落盘；二进制 Coq 检查器 ACCEPT；Python oracle ACCEPT 与计数；oracle 独立 decide；Coq `refdecide` 一致。含自环 `WALK 0 EID 0 X@A 7 -> 7`、oracle `LA=0 XA=1 LB=0 XB=0`、cross 四标签与 `CYCLE_STEPS 0 1 2 3`、TOPO 七节点/七见证与 A=3/B=3 |
| 3. 篡改与畸形 | 17 | 3a 缺失 eid `CYCLE 3 0 1 9`→REJECT(2)；3b 邻接破坏 `CYCLE 3 0 1 0`→REJECT；3c TOPO rank 交换→REJECT；3d origin 标签 `L→X` 翻转→REJECT；3e 环证书配 DAG 图→REJECT；3f 垃圾证书→解析错误(1)+`LYN CERTIFICATE PARSE ERROR`；3g 缺 END→(1)；3h 三字段图→`LYN PARSE ERROR`+`LINE 2`；坏标签 `Z A 0 1`→`edge tag must be L`；缺文件→stderr `LYN DRIVER ERROR`(1)。每项关键反例同时要求 Python oracle 拒绝 |
| 4. oracle 自洽 | 1 | oracle 自己的规范环证书 `CYCLE 0 1 2 3` 被其自身核验接受 |
| 5. 十万边规模 | 27 | 生成器在 `python3 -I` 下运行；边数精确 100000；两案例 decide 退出码与全部报告标记；四个 RSS 门禁；<180 s 时限；证书非空；二进制 verify ACCEPT 且 kind 行步数/节点数正确；Python oracle verify/decide 的完整计数串一致 |

套件把全部产物写到 `build/testwork/`（夹具、证书、各进程 stdout/stderr、
`summary.txt`），退出码 0 当且仅当 0 失败。复现：

```bash
python3 -I -u tools/test_all.py     # 直接运行（约 10 s）
```

## 9. 独立核对环的方式（失败交付物的可审计性）

对任意 CYCLE 判定，第三方可以：

1. 打开 `--cert-out` 写出的 `.lyncert`，得到 `CYCLE <eid...>`；
2. 用 `bin/lineage verify <graph.lyn> <cert>` 得到 Coq 检查器的
   `RESULT ACCEPT`（其可靠性由 `verify_cert_sound` 保证）；
3. 或用独立 oracle：`python3 -I tools/lineage_ref.py verify <graph> <cert>`；
4. 对照报告中的 `WALK` 行与原始 `.lyn` 的边序号：每个 eid 对应唯一一条
   带 `A/B`、`L/X` 标签的边，步序列首尾闭合、邻接相接。
   `examples/cross_table.lyn` 的注释本身给出了 eid→边的对照表，
   环 `3→0→1→2→3` 混合两个系统与两种边种类；
   `examples/self_loop.lyn` 给出长度 1 的别名自环 `X A 7 7`。

## 10. 备注

- 交付物不包含、也不需要任何网络资源或第三方 OCaml/Python 包；
  Python 脚本仅用标准库，读取数据的运行一律使用 `python3 -I`。
- `build/` 内为可再生产物（含本次实测日志 `final_suite.log`、
  `demo_audit.txt`、`testwork/summary.txt`）；源码交付物是
  `coq/`、`src/`、`tools/`、`examples/`、`Makefile` 与本 README。
- 本分支 `pointwise-delivery` 的工作区改动尚未提交 git（按约定仅在明确
  要求时提交）；需要时可按仓库规范创建提交。
