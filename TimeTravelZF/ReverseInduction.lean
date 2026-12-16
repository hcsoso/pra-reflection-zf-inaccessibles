import TimeTravelZF.ReverseCertificate

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace Script
open ZF.ScriptStack
namespace Certification
variable (c : Certification)

def inductionProof (r : c.Rules) (p s i : Term n) : Proof Δ (c.inductionClaim p s i) := by
  let A := c.inductionClaim (rise p) (rise s) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (.eq _ _) (.eq _ _))) ?_ ?_
    · simp only [A,inductionClaim,atIndex,valid,stackAt,builtAt,values,rewind,beginPass,savedLog,logged,
      lower,Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
      Term.subst_zero,Term.subst_one,dropRise,Term.subst,Fin.cases_zero]
      exact c.firstCase r _ _
    · simp only [A,inductionClaim,atIndex,valid,stackAt,builtAt,values,rewind,beginPass,savedLog,logged,
      lower,atSuccessor,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
      Term.subst_zero,Term.subst_one,stepRise,Term.subst,Fin.cases_zero]
      exact c.nextCase r _ _ _
  simpa only [A,inductionClaim,atIndex,valid,stackAt,builtAt,values,rewind,beginPass,savedLog,logged,
      lower,Formula.instantiate,Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,
      Term.subst_zero,Term.subst_one,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def certifiedAt (r : c.Rules) (p s j : Term n)
    (ok : Proof Δ (.eq (stackAt c.expand p s) .one)) (le : Proof Δ (lower p j)) :
    Proof Δ (c.atIndex p s j) :=
  c.indexEq p s (gapTwice le)
    (.impElim (.impElim (c.inductionProof r p s _) ok) (gapBound le))

def assembled (g f : Program 2) (p s : Term n) :=
  Term.unary (assembleP g) (savedLog f p s)

def certifiedAssembly (r : c.Rules) (p s : Term n)
    (ok : Proof Δ (.eq (stackAt c.expand p s) .one)) :
    Proof Δ (c.valid s (assembled c.build c.expand p s) (assembled c.witness c.expand p s)) :=
  c.transfer (runZero _ _).symmEq (builtEnd _ _ _ _).symmEq (builtEnd _ _ _ _).symmEq
    (c.certifiedAt r p s .zero ok (withinOf (zeroAdd p)))

end Certification

def sourcePair (w build : Program 2) (test : Program 3) : Certification :=
  ⟨rules,build,w,test⟩

def outputStack (g : Program 2) (p : Term n) :=
  Term.unary (assembleP g) (.unary frameTrace p)

def sourceAssembly (g w : Program 2) (test : Program 3) (r : (sourcePair w g test).Rules)
    (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    Proof Δ (.eq (.ternary test (firstState p .zero) (outputStack g p) (outputStack w p)) .one) := by
  have a := (sourcePair w g test).certifiedAssembly r p _ (refutationEnd p ok)
  have e := frameTraceEquation (Δ := Δ) p
  exact (sourcePair w g test).transfer (.refl _) (mapOne (assembleP g) e)
    (mapOne (assembleP w) e) a

def proofAssembly (g w : Program 2) (test : Program 3) (r : (sourcePair w g test).Rules)
    (p a : Term n) (ok : Proof Δ (.eq (.binary checkZF p a) .one)) :
    let s := firstState p (denied a)
    Proof Δ (.eq (.ternary test s (Certification.assembled g rules p s)
      (Certification.assembled w rules p s)) .one) :=
  (sourcePair w g test).certifiedAssembly r p _ (.conjRight (proofEnd p a ok))

end Script

end TimeTravelZF.Aux.Replay.Numeric.Internal
