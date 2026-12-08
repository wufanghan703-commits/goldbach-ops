t = open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\bilinear.txt", encoding="utf-8").read()
i = t.find("Theorem 1")
print(t[i-200:i+2600])