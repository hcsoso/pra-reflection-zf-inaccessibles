import TimeTravelZF.CertificateSessionMinimumSeedDenotationClose
import TimeTravelZF.CertificateSessionMinimumSeedDepthCompile
import TimeTravelZF.BoundaryTISpecializeShape
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering
open TreeScan.Library.Partial
open TreeScan.Travel.Inputs.Archive.Links (compatible)
open TreeScan.Travel.Inputs.Archive.Links
open Library.Partial.Walk
variable {n : Nat} {Δ : List (Formula n)} {a b c e x y u v d r s t f g : Term n}
set_option maxHeartbeats 750000

/-- At depth d the walk has used exactly d units of its initial allowance.
Recording this equation lets the two sides start with different allowances. -/
def remaining (r d : Term n) := Term.binary .sub r d
def ready (r u d a : Term n) :=
  let w := remaining r d
  let k := Rename.key r u
  Formula.conj (Internal.lower w a)
    (.conj (Internal.lower (.unary .leftCode k) w) (.eq (Rename.depth k w) d))
def visit (r u d a : Term n) := entry true a (remaining r d) (Rename.key r u)
def link (r s u v d a b : Term n) :=
  Formula.conj (compatible a b) (.imp (.conj (ready r u d a) (ready s v d b))
    (.eq (visit r u d a) (visit s v d b)))

def room (h : Proof Δ (ready r u d a)) :
    Rename.Room Δ a (remaining r d) (Rename.key r u) :=
  ⟨h.conjLeft,h.conjRight.conjLeft⟩

def below (h : Proof Δ (ready r u d a)) (l : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (ready r u d b) :=
  .conjIntro ((room h).below l).fits h.conjRight

def down (h : Proof Δ (ready r u d a)) (l : Proof Δ (Internal.lower a (.unary .succ b))) :
    Proof Δ (ready r u (.unary .succ d) b) := by
  have hr := room h
  have q := hr.bind l
  have z := subSucc (Δ := Δ) r d
  exact .conjIntro (replaceBound z.symmEq (.refl _) q.fits)
    (.conjIntro (replaceBound (.refl _) z.symmEq q.cap)
      ((mapTwo .sub (.refl _) z).eqTrans
        ((hr.deeper l).eqTrans (mapOne .succ h.conjRight.conjRight))))

def enter (r u : Term n) : Proof Δ (ready r u .zero r) := by
  have a := Rename.initial (Δ := Δ) r u
  have z := subZero (Δ := Δ) r
  exact .conjIntro (replaceBound z.symmEq (.refl _) a.fits)
    (.conjIntro (replaceBound (.refl _) z.symmEq a.cap)
      ((mapTwo .sub (.refl _) z).eqTrans (beginAt r u).depth))

def startVisit (r u : Term n) :
    Proof Δ (.eq (.binary (run true) r u) (visit r u .zero r)) :=
  (start true r u).eqTrans (mapTwo (paramCourse (step true))
    (mapTwo .pairCode (.refl _) (subZero r).symmEq) (.refl _))

def finish (h : Proof Δ (link a b u v .zero a b)) :
    Proof Δ (.conj (compatible a b) (.eq (.binary (run true) a u) (.binary (run true) b v))) :=
  .conjIntro h.conjLeft ((startVisit a u).eqTrans
    ((h.conjRight.impElim (.conjIntro (enter a u) (enter b v))).eqTrans (startVisit b v).symmEq))

def readTerm (h : Proof Δ (ready r u d f)) (a : Term n) :
    Proof Δ (.eq (result true a (remaining r d) (Rename.key r u)) (TermLink.close d u a)) :=
  mapTwo (Walk.op true) (.refl _) (mapTwo .pairCode h.conjRight.conjRight (pairFields.right _ _))

def readPair (h : Proof Δ (ready r u d f)) (j : Nat) (hj : j = 6 ∨ j = 7) (a b : Term n) :
    Proof Δ (.eq (visit r u d (joinCode j a b))
      (joinCode j (TermLink.close d u a) (TermLink.close d u b))) :=
  (terms true j hj a b _ _).eqTrans
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (readTerm h a) (readTerm h b)))

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
