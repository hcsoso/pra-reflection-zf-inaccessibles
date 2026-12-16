import TimeTravelZF.LinkVaultShadowRouteChildren

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
namespace Route
variable {send : Bool}
def annotation (send : Bool) (a u t : Term n) := if send then moved a u t else t
def kept (send : Bool) (a u : Term n) (ok : Proof Δ (denial q t r)) :
    Proof Δ (denial q (annotation send a u t) r) := by
  cases send
  · exact ok
  · have frame : Proof Δ (.eq (Annotation.frame (moved a u t)) (Annotation.frame t)) :=
      Frozen.frameEq _ _ _ _ _ _ _ _ _ _ _
    have eq := Frozen.codeEq (mapOne .rightCode (mapOne bindings frame.symmEq)) (.refl (sourceF r))
    exact .impIntro ((Proof.impElim (PRA.under _ ok) assumeEq).eqTrans (PRA.under _ eq))

def built (send : Bool) (a u j c h : Term n) :
    Proof Δ (.eq (image send a u j c h)
      (node (Cert.header h (payload send j (physical c)) (annotation send a u (note c)) (pointer c))
        (left send a u j c h) (right send a u j c h))) := by
  cases send
  · exact Retype.equation _ _
  · exact Transport.equation _ _ _ _ _

def establish (ih : Proof Δ (below send s w a u j (index c h z))) :
    Proof Δ (claim send s w a u j c h z) := by
  let P := Cert.valid s w (formula c) (physical c) c
  let Q := compatible (formula c) h
  let R := valid (hd z) c z
  have old := PRA.under R (PRA.under Q (branchAssumption (Δ := Δ) P))
  have same := PRA.under R (branchAssumption (Δ := P :: Δ) Q)
  have ok := branchAssumption (Δ := Q :: P :: Δ) R
  have info := read (Proof.conjLeft old) ok
  have tag := (Proof.conjLeft (weak same)).symmEq.eqTrans (Proof.conjLeft info)
  have tests := Proof.conjRight info
  have prev := PRA.under R (PRA.under Q (PRA.under P ih))
  have checks : Proof (R :: Q :: P :: Δ) (facts h (payload send j (physical c))
      (annotation send a u (note c)) (pointer c) (left send a u j c h)
      (right send a u j c h) (hd z) (lhs z) (rhs z)) := by
    refine .conjIntro tag (.conjIntro (.conjLeft tests)
      (.conjIntro (kept send a u (.conjLeft (.conjRight tests)))
        (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
    · exact conjunction (PRA.under _ prev) (PRA.under _ old) (PRA.under _ same) (PRA.under _ ok) assumeEq
    · exact object (PRA.under _ prev) (PRA.under _ old) (PRA.under _ same) (PRA.under _ ok) assumeEq
    · exact number (PRA.under _ prev) (PRA.under _ old) (PRA.under _ same) (PRA.under _ ok) assumeEq
  have out := replace (built send a u j c h) (make checks)
  exact .impIntro (.impIntro (.impIntro (.conjIntro (.conjLeft ok)
    ((mapTwo (paramCourse Shadow.step) (mapTwo .pairCode (.refl _) (.conjLeft ok)) (.refl _)).eqTrans
      (.conjRight out)))))

def next (ih : Proof Δ (below send s w a u j i)) :
    Proof Δ (below send s w a u j (.unary .succ i)) := by
  have idx := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (fst i)) (.refl (snd i))).eqTrans
    (PairRange.allPairs i)
  exact advance ih (establish ((mapTwo (Inputs.check (test send)) idx (.refl _)).eqTrans ih))

def all (send : Bool) (s w a u j i : Term n) :
    Proof Δ (below send s w a u j i) := by
  let e := Retype.env s w a u j
  have shift : rise e = Retype.env (rise s) (rise w) (rise a) (rise u) (rise j) := by
    simp only [e,Retype.env,pair,rise,Term.rename_binary]
  let A := passes (test send) (.var 0) (rise e)
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (test send) e
    · simp only [A,passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      rw [shift]
      exact .impIntro (next (send := send) (s := rise s) (w := rise w) (a := rise a)
        (u := rise u) (j := rise j) (i := .var 0) assumeEq)
  unfold below passes bad
  simpa only [A,passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def retype (old : Proof Δ (Cert.valid s w f x c)) (same : Proof Δ (compatible f h))
    (ok : Proof Δ (valid q c z)) : Proof Δ (valid q (Retype.tree c h) z) :=
  earlier (all false s w .zero .zero .zero (.unary .succ (index c h z))) (withinSelf _) old same ok

def transport (a u j : Term n) (old : Proof Δ (Cert.valid s w f x c)) (same : Proof Δ (compatible f h))
    (ok : Proof Δ (valid q c z)) : Proof Δ (valid q (Transport.tree a u j c h) z) :=
  earlier (all true s w a u j (.unary .succ (index c h z))) (withinSelf _) old same ok
end Route
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
