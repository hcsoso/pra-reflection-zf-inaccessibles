import TimeTravelZF.BoundaryCopyMarks
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Sequence
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Travel.Birth Zero.PR
variable {n : Nat} {Δ : List (Formula n)} {N s t a b c p x y i j k : Term n} {rel : Program 3}
namespace Coverage
open Travel Travel.Inputs Travel.Inputs.Archive Travel.Agreement.ProofTree.Depth
variable {z d u v w m r l g : Term n}

def oldBody (s a d u v j z : Term n) :=
  Term.ternary Trip.pasteBoard u (snd s) (fields a d v j z)

def newMarks (p m d u : Term n) :=
  marksAfter (fst u) (Journey.pageMarks p (Travel.stamp d)) m

def pasteCoverage (a v j z : Term n) (old : Proof Δ (covers (dots s) m))
    (past : Proof Δ (saved (fst s) p)) (hit : Proof Δ (slot (fst s) (Travel.stamp d) u)) :
    Proof Δ (covers (fst (oldBody s a d u v j z)) (newMarks p m d u)) := by
  have listEq : Proof Δ (.eq (fst (oldBody s a d u v j z)) (Travel.pasted s u a)) :=
    (mapOne .leftCode (pairFields.right (fst s) (oldBody s a d u v j z))).symmEq.eqTrans
      (resultDots s a d u v j z)
  exact change listEq (.refl _) (combineCoverage (cap a) (readSaved past hit) old)

/-- The remaining equation concerns only the two board operations. -/
def pasteEquation := ∀ {n : Nat} {Δ : List (Formula n)} (s p m a d u v j z : Term n),
  Proof Δ (nonzeroTerm (credit a)) →
  Proof Δ (.eq (Journey.copied s p m a d u v j z)
    (Journey.pane (oldBody s a d u v j z) (newMarks p m d u)))

def pasteOfEquation (eq : pasteEquation) : pasteGoal := by
  intro n Δ N s r x z y t j a b c d u v w h guard
  let p := fst r
  let m := Journey.currentMarks r
  let q := oldBody s a d u v j z
  let f := newMarks p m d u
  have src := split h
  have past := (View.restore src.1).1
  have bodyEq := eq s p m a d u v j z guard.paid
  have both : Proof Δ (View.same q (Journey.copied s p m a d u v j z)) :=
    (Journey.paneEq q f).eqTrans (mapTwo View.new bodyEq.symmEq (.refl _))
  have cov := pasteCoverage a v j z src.2.2 src.2.1 guard.past
  have now : Proof Δ (board q (Journey.pane q f)) := change (.refl _) (marks _ _ _ _) cov
  exact join (View.accept N past both) (pack src.2.1 (moveBoard (.refl _) bodyEq now))

def localOfEquation (eq : pasteEquation) : systems.Local (Ticks.joint check) :=
  localOfPaste (pasteOfEquation eq)
end Coverage

end TimeTravelZF.Inaccessible.Deduction.Sequence
