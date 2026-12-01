# ECPP 证书工具链（PARI/GP → Lean）

面向 Goldbach desk 的 `Rfc11*` 系列锚点题（例如 `rfc11-top316-*`）：
题目要求 `Nat.Prime (10^316 - t)`，Lean 侧可核验的证书格式由
`lean/Conjectures/Goldbach/Rfc11Top316AnchorBank.lean` 定义：

* `Rfc11Top316Batch.Row` = `(n, a, b, x, y, discInv)`
* `checkRows terminal rows`：每行是 `Z/n` 上的曲线 `y² = x³ + a·x + b`，点 `(x,y)` 的阶为素数
  `q = 下一行的 n`，并要求 `4n < (q−1)²`；最后一行的 `q` 是 terminal
* `prime_of_checked_rows hTerminal hCheck : (firstValue terminal rows).Prime`

PARI/GP 的 `primecert` 正是这条链。两个脚本负责搬运：

## 1. 生成证书（需要 gp.exe）

```
python tools/ecpp_pari.py <N十进制> cert.json --gp <gp.exe 路径>
```

输出 `cert.json`：`{"target", "terminal", "steps":[{n,a,b,q,x,y}, …]}`。
脚本会做基本自检（`n % 6 ∈ {1,5}`、点在曲线上、判别式非零、Hasse 不等式、链连续）。

安装（Windows）：`Pari64-2-19-1.exe` 静默安装 `pari-setup.exe /S /D=<目录>`，
然后 `<目录>/gp.exe`。注意 `gp` **不支持 `-e "表达式"`**（会被当成文件名），而 `primecert`
默认栈 8 MB 会溢出，必须 `-s 2000M`（脚本已处理）。

## 2. 转成 Lean 证明

```
python tools/ecpp2lean.py cert.json EcppLemma.lean --namespace EcppLemma
```

生成：

```lean
import Conjectures.Goldbach.Rfc11Top316AnchorBank
namespace EcppLemma
open Rfc11Top316Batch
def rows : List Row := [ ⟨…⟩, … ]
theorem terminal_prime : Nat.Prime <terminal> := by primality
theorem target_prime : Nat.Prime <N> :=
  prime_of_checked_rows (terminal := <terminal>) terminal_prime
    (rows := rows) (by decide +kernel)
end EcppLemma
```

放到 `goldbach-proofs/lean/Conjectures/...` 下用 `lake env lean` 编译即可
（前提是 `Conjectures.Goldbach.Rfc11Top316AnchorBank` 已 `lake build`；
它 1.6 MB，首次构建较慢）。

## 已跑通的例子

* `N = 10^60 + 7`：PARI 给出 7 步证书，terminal = 194397853713919；
  转换后的 Lean 文件是 `evidence/ecpp/10e60plus7.lean`。

## 说明

* 证书生成的唯一"数学"来源是 PARI 的实现；本工具只负责格式搬运与自检，
  所以审计时只需相信 Lean 内核 + `prime_of_checked_rows` 的证明（它只用到
  Hasse 界与点阶，见该模块 496–524 行）。
* 目前尚未完成的：316 位数 `primecert` 的运行时间实测（PARI 通常几分钟到几小时，
  视证书链长度而定）。
