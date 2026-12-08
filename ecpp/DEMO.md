# ECPP 证书流水线：速度演示

环境：PARI/GP 2.19.1（D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\pari\gp.exe），本机 Windows。

| 目标 n | 位数 | ECPP 步数 | 计算耗时 | 生成 desk Row 全流程 |
|---|---|---|---|---|
| nextprime(10^72) = 10^72 + 39 | 240 | 6 | **41 ms** | 未跑（同 316 位流程） |
| 10^316 − 55301 | 1050 | 49 | **1.7 s** | **7.6 s**（PARI 1.7s + Python 5.9s） |
| 10^1000 − 1769 | 3322 | 131 | 10,811 s | 未跑（131 行，纯 Python 约数十秒） |

## 已破解的格式（PARI `primecert(N)` flag=0）
每步 `(N, t, s, a, (x, y))`：
- `m = N + 1 − t` 曲线阶，`s | m`；
- 曲线 `a4 = a`、`a6 = y² − x³ − a·x (mod N)`，点 `P=(x,y)` 满足 `m·P = O` 且 `(m/s)·P ≠ O`；
- 链 `N_{i+1} = m_i / s_i`；`discInv = (4a4³ + 27a6²)⁻¹ mod N`。

已验证：`10^60+7` 7/7、`10^316−55301` 49/49 的 `on_curve`、`discInv`、阶条件全部通过（`verify_cert.py`、`gen_rows2.py`）。

## 复现
```powershell
$env:GIT_CONFIG_COUNT='0'
Set-Location D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp
# demo.gp 内容见下
.\pari\gp.exe -q -f demo.gp
```
`demo.gp`:
```
default(parisizemax,2G);
P=nextprime(10^72);
print("P=",P);
t=getwalltime(); v=primecert(P); t2=getwalltime();
print("steps=",#v," ms=",t2-t);
```

结论：ECPP 计算侧在 240–1050 位都已是秒级；真正的难点是 Lean 侧把全部 `Row` 的阶条件（`P` 的乘点与 `discInv`）kernel 验证进单个 ≤2 MiB 文件。