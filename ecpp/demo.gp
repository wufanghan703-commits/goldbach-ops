default(parisizemax,2G);
P=nextprime(10^72);
print("P=",P);
t=getwalltime(); v=primecert(P); t2=getwalltime();
print("steps=",#v," ms=",t2-t);
