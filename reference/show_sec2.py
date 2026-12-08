t = open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\bilinear.txt", encoding="utf-8").read()
for key in ["(2.17)", "(2.18)", "Theorem 2.", "(3.4)", "conjectur"]:
    i = t.find(key)
    print("="*20, key, "at", i)
    if i >= 0:
        print(t[max(0,i-500):i+900].replace("\n"," "))
        print()