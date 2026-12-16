import TimeTravelZF.LinkRow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

def linked (log k ctx a refs : Term n) := aligned test (pair log k) ctx a refs

def formulaEq (e : Proof Δ (.eq f h)) : Proof Δ (compatible f h) :=
  .conjIntro (mapOne (course shapeStep) e) (mapOne gradeCode e)

def join (l : Proof Δ (compatible f h)) (r : Proof Δ (compatible h t)) : Proof Δ (compatible f t) :=
  .conjIntro ((Proof.conjLeft l).eqTrans (.conjLeft r))
    ((Proof.conjRight l).eqTrans (.conjRight r))

def choose (all : Proof Δ (linked log k ctx a refs)) (hit : Proof Δ (mem ctx (neg f))) :
    Proof Δ (pointsTo log k f (pick ctx a (neg f)) (pick ctx refs (neg f))) := by
  have e := decode (Proof.conjRight (Proof.conjRight (select all hit)))
  have h := Proof.impElim e (headEq _ _)
  exact .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (join (formulaEq (tailEq (.numeral 8) f).symmEq) (.conjRight (.conjRight h))))

def promoteRow (old : Proof Δ (row test (pair log k) f t r))
    (le : Proof Δ (Internal.lower m k)) :
    Proof Δ (row test (pair log m) f t r) := by
  refine encode (.impIntro ?_)
  have h := Proof.impElim (PRA.under _ (decode old)) assumeEq
  exact .conjIntro (extendBound (PRA.under _ le) (.conjLeft h)) (.conjRight h)

def promote (old : Proof Δ (linked log k ctx a refs)) (le : Proof Δ (Internal.lower m k)) :
    Proof Δ (linked log m ctx a refs) :=
  build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (promoteRow (atRow (PRA.under _ old) assumeEq) (PRA.under _ le)))

def appendRow (x : Term n) (old : Proof Δ (row test (pair log k) f t r)) :
    Proof Δ (row test (pair (snoc log x) k) f t r) := by
  refine encode (.impIntro ?_)
  have h := Proof.impElim (PRA.under _ (decode old)) assumeEq
  exact .conjIntro (.conjLeft h) (.conjIntro (Birth.keep x (.conjLeft (.conjRight h)))
    (.conjRight (.conjRight h)))

def append (x : Term n) (old : Proof Δ (linked log k ctx a refs)) :
    Proof Δ (linked (snoc log x) k ctx a refs) :=
  build (.conjLeft old) (.conjLeft (.conjRight old))
    (.impIntro (appendRow x (atRow (PRA.under _ old) assumeEq)))

def availableNow (log ctx a refs : Term n) := linked log (size log) ctx a refs

def grow (x : Term n) (old : Proof Δ (availableNow log ctx a refs)) :
    Proof Δ (availableNow (snoc log x) ctx a refs) :=
  promote (append x old) (replaceBound (Birth.length log x).symmEq (.refl _) (withinNext (withinSelf _)))

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
