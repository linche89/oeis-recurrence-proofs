# 复核与重现说明

本文件说明如何重放已经保存的正式证书，并把**精确恒等式证明**、**有限下界证书**和**有限诊断**分开。运行入口为本目录下的 `run_checks.py`。完整结论、最终全局递推的入口和范围以同目录最终 README/STATUS 为准。

所有原相对路径都保留在 `research/continuation_10_14/` 下；#14 的一个独立对照程序还使用本包已附带的 `research/ehrhart/reproduce_a393394.py`。正式检验不依赖旧项目目录，不需要网络，也不调用候选发现、jet、插值或 CRT 程序。

## 1. 证明材料与机器检验的对应关系

### #10：精确谱分量证书

| 分量 | 交付递推阶数 | 系数最高次数 | 正式递推文件 |
|---|---:|---:|---|
| 4 | 5 | 24 | `recurrence10/orbit4_recurrence_order5.json` |
| 22 | 12 | 54 | `spectral22/orbit22_recurrence_order12.json` |
| 31 | 253 | 16 | `spectral31/orbit31_recurrence_order253.json` |
| 211 | 145 | 9 | `combinatorics10/orbit211_recurrence_order145.json` |
| 1111 | 1 | 0 | $b_{n+1}+3b_n=0$，见全局谱分解证明 |

表内目录均相对于 `research/continuation_10_14/`。这些分量递推用于 $n\ge1$，不以非空行的谱公式推断 $n=0$。它们的原始振幅、Jacobian、连接矩阵、精确微分项与标量算子关系由正式 checker 检验。4、22 的压阶结果另有完整整数 Ore 恒等式；checker 读取已经保存的乘子逐项检验，不重新猜测算子。

`combinatorics10/common_22_211_order4.json` 是 22 与 211 的四阶公共递推因子。其独立整数 checker 验证两个包含关系、领先系数的正性和列明的基本公共解。这是分量模块的精确关系，不是数值秩猜测。

将分量关系转回原始 A264947、并把分量和变成一个标量递推，还需要阅读：

- `root/spectral_mellin_bridge10.md`：原序列、有限代数覆盖、闭周期和 Mellin 分部积分之间的桥接。
- `root/squarefree_global_recurrence10.md`：最终不含待定秩参数的全局构造；`global10/recurrence_spec.json` 给出固定整数输入与全部系数公式。
- `recurrence10/bridge_independent_audit.md` 及全局独立审核：说明审查的具体范围。

有限样本上的递推代入不能替代上述桥接。行列式形式的全局系数若未展开，仍应按最终规格中的固定有限公式理解，不能把一个有限域秩观测当作全部符号秩的证明。

### #14：全阶证明与有限诊断

全阶树/行列式展开的证明是 `generating14/explicit_expansion.md`；全收敛圆盘上的 Borel–Laplace 完成为 `root/borel_laplace14.md`。两个方向的独立审核分别位于 `root/explicit_expansion14_audit.md` 和 `generating14/independent_audit.md`。

相关 Python 程序验证有限范围内的固定点二项矩、直接模式规避计数、实际代数核的非递归树公式，以及矩阵树展开。它们能检查归一化、符号、阶乘和位移截断实现，但**不能单独证明全阶公式或积分交换的合法性**；后者来自上述完整数学证明。

## 2. 运行环境

实际验证环境使用 Python 3.12.14、SymPy 1.14.0、NumPy 2.3.5。基本需求为：

- Python 3.12 与 SymPy：精确整数、多项式及有理函数恒等式。
- NumPy：独立的整数模消元检查；这里不作浮点秩计算。
- `g++`（C++17）与 GMP 开发库：四阶公共因子的正式整数 checker。
- `g++` 的 OpenMP 支持：两种定义计数程序，仅在选择计数诊断或重新生成完整数据时需要。

22 的可选 GMP 乘法库只用于加速。`run_checks.py` 会在临时副本中尝试编译；无法编译该加速器时，22 的检验仍可使用普通精确整数乘法。公共因子 checker 本身使用 GMP，所以运行 `shared_22_211` 或 `shared_211_31` 时需要相应编译环境。

请使用默认 Python 参数，不加 `-O`：这些正式 checker 的数学条件使用断言，入口程序会拒绝禁用断言的运行方式。没有预编译二进制文件随包交付。

## 3. 推荐执行顺序

先进入本交付目录，执行：

```bash
python run_checks.py --list
python run_checks.py --check-files
python run_checks.py --all --dry-run
```

`--check-files` 只核查输入路径、Python 语法、4/22/全局构造的正式文件清单哈希和下界数据文件哈希，不声称重放了数学证明。`--dry-run` 列出将执行的程序，不启动长计算。

重放精确分量证明及精确递推转换：

```bash
python run_checks.py --proofs
```

重放有限下界证书：

```bash
python run_checks.py --lower-bounds
```

运行有限组合诊断：

```bash
python run_checks.py --diagnostics
```

运行以上三类全部检查：

```bash
python run_checks.py --all
```

`--all` 不重新生成两份完整计数表。完整定义计数是单独的较长计算：

```bash
python run_checks.py --regenerate-terms
```

它会分别从定义计算模 $1000000007$ 的 $n=0,\ldots,1000$ 项，以及模 $65521$ 的 $n=0,\ldots,1480$ 项，然后与交付表逐项比较。原始 1000 项计数在记录环境中约需七分钟；这是运行观察，不是数学证书的一部分。

每个检查也可以单独选择，例如：

```bash
python run_checks.py --check type22_optimized
python run_checks.py --check type31_base --check type31_mellin
python run_checks.py --check shared_22_211
python run_checks.py --check gf14_literal_trees
```

## 4. 冻结文件保护与输出

入口程序先检查正式输入，再把包复制到临时工作目录，在副本中运行。某些原 checker 会更新报告文件；这些更新不会改变交付包中的冻结证书。每项检验开始前，它列明的所有输入都会从冻结包重新复制到工作副本，避免前一项检验更新的用时等报告元数据影响后续输入哈希。临时编译出的 C++ 程序和可选共享库也不会写入正式目录。

新的日志和总报告写入 `check_runs/<UTC 时间>/`。可以显式指定一个尚不存在的输出目录：

```bash
python run_checks.py --proofs --output /tmp/oeis_proof_replay
```

`report.json` 按检查记录类别、结果和用时；各检查有独立日志。出现失败时入口停止，不会把未执行的项目记为 PASS。这里的 PASS 表示相应 checker 已完成它所声明的条件，不自动扩大为其他命题的证明。

31、211 的 Mellin 程序会从已证微分算子重新生成递推。入口额外比较重新生成结果与冻结文件的 **全部系数数组、阶数和次数**，不是仅检查程序正常退出。

## 5. 有限下界证书究竟证明什么

`combinatorics10/lower_bound_certificates.json` 明确给出项表哈希、素数、行列顺序、起点和非零行列式。矩阵为

\[
M_{n,(j,k)}=n^k a_{n+j},
\qquad n=1,\ldots,(r+1)(d+1).
\]

非零模素数行列式严格排除在所列阶数/次数矩形内、对每个 $n\ge1$ 成立的非零有理多项式递推。这是一个有限证书支持的数学排除结论；它不产生新的递推，也不自动排除只从更晚起点开始成立的关系。

本包保留两份完整项表。旧版 65521 项表与扩展表所需前缀逐字节相同，故第二条 961 阶小行列式证书在包内改为引用已附带的扩展表，行列式值完全未变。适配过程记录在 `PACKAGING_ADAPTATIONS.json`。

`minor_numpy` 是对 961 阶、模 $1000000007$ 行列式的独立整数检查；`minor_numpy_36_37` 与 `minor_numpy_37_36` 独立重放两个 1406 阶、模 $65521$ 的非零小行列式，预期结果分别为 41887 与 33019。`minor_cpp` 再用另一套整数实现重放全部四条证书。它们依赖项表来自定义计数这一前提。该定义计数的推导见 `counting_and_lower_bound.md`，两套实现的短前缀比较属于诊断；完整表可用上一节的单独命令重新计算。

## 6. 包内适配与依赖审查

`PACKAGING_ADAPTATIONS.json` 记录了以下改变：

1. 211 的正式 operator/certificate 与原先已经完整检验过的候选数学 payload 逐项相同，仅状态元数据不同。包内 checker 改为只读正式文件，全部代数条件保持不变。
2. 31 checker 移除了不再附带的候选回退路径，正式输入和代数条件不变。
3. 上述 65521 数据引用改为相同前缀的扩展表。
4. 入口在每项检验开始前恢复其声明的冻结输入，确保独立检验之间没有报告元数据污染。

没有为这些路径适配重复一遍已经通过的百秒级恒等式运算；它们不改变被检查的数学数据。包内没有依赖被排除的候选、jet、CRT、探索原始数据或平台二进制。

原目录结构对 #14 的跨目录对照导入有实际作用，请不要只移动一个 checker 而丢弃其同目录 JSON 或 `research/ehrhart/` 中的对照程序。入口会在运行前检查已注册依赖。

## 7. 最终全局检查及其范围

本目录 `checks_extra.json` 已注册四个实际入口：

| 检查名 | 类别 | 具体范围 |
|---|---|---|
| `global_scalar_structure` | 精确证书与结构复核 | 分量输入重建、公共因子证书关联、九个精确独立核方向、406 阶非零模素数子式，并检查清分母状态传播与主公式的小规模精确实例 |
| `shared_211_31` | 精确恒等式 | 在 $\mathbb Z[n]$ 中逐项重放 211/31 两个正式递推对四阶公共右因子的包含关系 |
| `global_cofactor_diagnostics` | 有限诊断 | 在 $n=1,2,7,31,100$ 将辅助固定 epsilon 余子式与独立定义计数比较；不作为最终 $q(G)$ 系数的直接求值 |
| `global_symbolic_small_examples` | 有限诊断 | 单独运行主公式展开算法的小矩阵精确例子，含重复分量与重复非零 Gram 特征值 |

可单独执行：

```bash
python run_checks.py --check global_scalar_structure
python run_checks.py --check shared_211_31
python run_checks.py --check global_cofactor_diagnostics
python run_checks.py --check global_symbolic_small_examples
```

`global_scalar_structure` 默认重用已经保存且匹配数学输入的两个公共因子精确证明报告。`--proofs` 同时包含两个公共因子的独立重放，因此不会仅凭日志声称复现了因子包含关系。211/31 包含关系的实际完整重放约需数分钟。

主公式的所有指标证明是 `root/squarefree_global_recurrence10.md`，独立审核是 `global10/squarefree_gram_independent_audit.md`。它用符号域 $\mathbb Q(n)[z]$ 中的首一 gcd 定义系数；在有限域或某个整数点现场重新取 gcd，不等于对该全局公式求值。

全部命令都**不执行** 416 状态特征多项式、符号 gcd 和 417 个最终系数的完整展开。`global10/symbolic_coefficients.py` 附有精确展开实现，供有足够资源时使用；本包的证明与默认复核不要求展开这些巨大多项式。有限实例和辅助余子式诊断不能替代主公式的全指标数学证明。
