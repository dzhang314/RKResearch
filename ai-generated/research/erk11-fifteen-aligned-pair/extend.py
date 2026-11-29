"""The physical fifteenth and sixteenth rows and actual weighted readouts, generic over the coefficient field."""
def route(A,out,th,Q):
 O=Q(1);Z=Q(0);v=sum(A[13],Z);u=sum(A[12],Z);alpha=out[1][13];gamma=out[2][13]
 delta=[Z]*13+[-O,O]
 A15=A+[[x+y for x,y in zip(A[-1]+[Z],th)]]
 pair=[w[:-1]+[w[-1]-weight,weight] for w,weight in zip(out[:2],[alpha,gamma])]
 B=gamma/(u-v)
 A16=A15+[[a+t+(u-v)*d for a,t,d in zip(A[12]+[Z]*3,th+[Z],delta)]]
 row=out[0]+[Z,Z];row[13]=row[13]-(alpha-B);row[14]=alpha-B;row[12]=row[12]-B;row[15]=B
 return A15,pair,A16,row
