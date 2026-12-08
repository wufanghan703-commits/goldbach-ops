import re
t = open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\bilinear.txt", encoding="utf-8").read()
flat = re.sub(r"\s+", " ", t)
for key in ["applications", "Sali", "Theorem 4", "Theorem 5", "Theorem 6", "integer points", "divisor"]:
    i = flat.find(key)
    print("="*10, key, i)
    if i>=0:
        print(flat[max(0,i-250):i+700])
        print()