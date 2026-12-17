import TimeTravelZF.InaccessibleTravel
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open GraphFacts
variable {p b : Board} {key marker pivot : Dot} {n j z i : Nat}

/-- U₁ is slot zero. On the restored side x,a,p,Q,y have slots
1 through 5. On the current side the same five slots become 6
through 10, followed by the marker T at 11. -/
def sample : List Move :=
  [.draw [.roof 0,.roof 1,.roof 0,.roof 0],
   .draw [.roof 0,.roof 1],.travel 3 4 6 3]

def sampleTest : Bool :=
  match run 1 2 (seed 1 2) sample with
  | none => false
  | some s =>
    let b := s.now
    b.same 1 6 && b.same 2 7 && b.below 5 9 && b.below 9 10 &&
      b.below 10 0 && b.below 0 7 && !b.below 2 9 && !b.same 3 8 &&
      (b.ordinary 1 3).map Dot.credit == some 2 &&
      (b.ordinary 1 8).map Dot.credit == some 1 &&
      b.marks.contains (3,4) && b.marks.contains (8,9) &&
      !b.marks.contains (3,9) && b.counter == 0 && s.pages.length == 6

#guard sampleTest
#guard legal 0 1 [.draw [.roof 0,.roof 0]]
#guard !(legal 0 1 [.draw [.roof 1]])
#guard !(legal 1 1 [.draw []])
#guard legal 2 1 [.descend 1,.descend 0,.draw [.insert 0,.roof 1]]
#guard !(legal 2 1 [.descend 0,.descend 1])
#guard !(legal 1 2 [.draw [.roof 0],.draw [.roof 0,.roof 1],.travel 1 2 3 1])
#guard !(legal 1 2 [.draw [.roof 0,.roof 1,.roof 1],.travel 1 2 3 1])
#guard !(legal 1 2 [.draw [.roof 0,.roof 0],.travel 1 2 0 1])
#guard !(legal 1 2 [.draw [.roof 0,.roof 0,.roof 1],.travel 1 2 3 0])

end TimeTravelZF.Inaccessible
