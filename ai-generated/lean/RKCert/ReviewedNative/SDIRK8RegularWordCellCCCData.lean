module

public import RKCert.ReviewedNative.GradedMarkedCellModel

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.MarkedCell
def dataCCC : Cell
  | 0,0=>[240]
  | 0,1=>[-600,768]
  | 0,2=>[480,-1920,672]
  | 0,3=>[-120,768,-672]
  | 1,0=>[-600,1920]
  | 1,1=>[1500,-6720,5376]
  | 1,2=>[-1200,8640,-15120,4032]
  | 1,3=>[300,-2880,7056,-4032]
  | 2,0=>[480,-4800,6720]
  | 2,1=>[-1200,13536,-30240,16128]
  | 2,2=>[960,-13440,48384,-50400,10080]
  | 2,3=>[-240,3936,-18144,26208,-10080]
  | 3,0=>[-120,1920,-6720]
  | 3,1=>[300,-5184,22176,-16128]
  | 3,2=>[-240,4800,-27216,44352,-10080]
  | 3,3=>[60,-1344,9072,-20160,10080]
  | _,_=>[]

end RKResearch.Certified.Graded.DepthEight.MarkedCell
