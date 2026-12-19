import TimeTravelZF.BoundaryTIVolumeIndex
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Volume
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

variable (b : Book) {q : Program 3}

open Index (legacy legacyEq)
def rule (q : Program 3) := eitherP (legacy q) (lookup b (entries b))
def promote (ok : Proof Δ (provesAt q x g)) : Proof Δ (provesAt (rule b q) x g) := by
  have parts := recover ok
  have src := Proof.conjRight parts
  exact enter ((atLive (rule b q) (liveOf src)).eqTrans ((branchEq (legacy q) (lookup b (entries b)) x _ _).eqTrans
      (firstChoice _ ((legacyEq q _ _ _).eqTrans src)))) (.conjLeft parts)

def quoted (q : Program 3) (e : List Bool) (mem : e ∈ entries b) (eq : Proof Δ (.eq x (address b e)))
    (live : Proof Δ (nonzeroTerm x)) (same : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (provesAt (rule b q) x g) :=
  enter ((atLive (rule b q) live).eqTrans ((branchEq (legacy q) (lookup b (entries b)) x _ _).eqTrans
    (secondChoice _ (intro b (entries b) e _ _ mem eq)))) same

def Cases (Δ : List (Formula n)) (x g : Term n) (R : Formula n) :=
  ∀ e ∈ entries b, Proof Δ (.imp (.conj (.eq x (address b e)) (.eq (ctx x) g)) R)

def cases (ok : Proof Δ (provesAt (rule b q) x g))
    (normal : Proof Δ (.imp (provesAt q x g) R)) (quotes : Cases b Δ x g R) :
    Proof Δ R := by
  have parts := recover ok
  refine branchCases (a := (legacy q)) (b := lookup b (entries b)) (x := x) (.conjRight parts) ?_ ?_
  · exact .impIntro (.impElim (PRA.under _ normal) (enter
      ((legacyEq q _ _ _).symmEq.eqTrans assumeEq) (PRA.under _ (.conjLeft parts))))
  · refine .impIntro (elim (x := x) (l := .unary (scan (rule b q)) (lhs x))
      (r := .unary (scan (rule b q)) (rhs x)) b (entries b) assumeEq ?_)
    intro e mem
    exact .impIntro (.impElim (PRA.under _ (PRA.under _ (quotes e mem)))
      (.conjIntro assumeEq (PRA.under _ (PRA.under _ (.conjLeft parts)))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Volume
