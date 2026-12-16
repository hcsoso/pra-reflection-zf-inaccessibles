import TimeTravelZF.LinkSites

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

def memberLaw : Law where
  claim g a _ := .eq (.binary Lists.member g a) (.binary .contextMember g a)
  free _ _ _ := .eq _ _
  subst := by intros; simp only [Formula.subst,Term.subst_binary]

def memberRules : memberLaw.Rules where
  nil a _ := ((foldNil (.zero 1) Travel.hit a).eqTrans (.equation (.zero _))).eqTrans
    (memberNil a).symmEq
  cons := by
    intro m Γ x g a b ih
    exact (memCons x g a).eqTrans ((mapThree .ifZero (.refl _)
      (mapThree .ifZero (.refl _) (.refl .one) ih) ih).eqTrans (memberCons x g a).symmEq)

def memberBridge (p : Proof Δ (present g a)) : Proof Δ (mem g a) :=
  (memberLaw.prove memberRules g a .zero).eqTrans p

variable {q : Program 3}
def both (en : Proof Δ (enabled clashRule q (clashAddr f ctx) ctx)) :
    Proof Δ (.conj (mem ctx (neg f)) (mem ctx f)) := by
  have e := (clashTest (clashAddr f ctx) f ctx _ _
    (cellArgument .zero 0 f ctx .zero .zero) (.conjLeft en)).elim (.conjRight en)
  exact .conjIntro (memberBridge (.conjRight (.conjRight e))) (memberBridge (.conjLeft (.conjRight e)))

def childrenChecked (en : Proof Δ (enabled cutRule q (cutCell f ctx l r) ctx)) :
    Proof Δ (.conj (provesAt q l (push f ctx)) (provesAt q r (push (neg f) ctx))) := by
  have e := Proof.conjRight (cutElim (rule := q) (x := cutCell f ctx l r)
    (g := ctx) (.conjLeft en) (.conjRight en))
  have argEq := cellArgument (Δ := Δ) (.numeral 3) 2 f ctx l r
  have el := cellLeft (Δ := Δ) (.numeral 3) (tagTerm 2 f) ctx l r
  have er := cellRight (Δ := Δ) (.numeral 3) (tagTerm 2 f) ctx l r
  exact .conjIntro
    ((mapTwo (checkAt q) el.symmEq (mapTwo .nodeCode argEq.symmEq (.refl ctx))).eqTrans (.conjLeft e))
    ((mapTwo (checkAt q) er.symmEq (mapTwo .nodeCode
      (mapTwo .nodeCode (.refl (.numeral 8)) argEq.symmEq) (.refl ctx))).eqTrans (.conjRight e))

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
