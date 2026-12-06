ECPP 证书 -> desk Row 流水线（2026-12-06）

- verify_cert.py <export.txt>：解析 PARI primecertexport，逐段验 on-curve 与 (m/q)·P ≠ O。
  已验：c316.txt 49/49、c316_36077.txt 47/47、c316_37691.txt 32/32。
- gen_rows.py <export.txt>：生成 desk 格式 Row(n,a4,a6,x,y,discInv)，并验 discInv·(4a4^3+27a6^2) ≡ 1 (mod n)。
  已验：exp60.txt（n=10^60+7）7 行全部通过，输出 rows60.json。

注意：此前"20 例满足某论文 Thm 5"的说法源自错误引用（arXiv:2511.21887 实为 CVPR 论文），已撤回；
上述两项是自洽、可复现的部分。