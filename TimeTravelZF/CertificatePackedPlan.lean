import TimeTravelZF.CertificatePackedInputs

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

structure Plan where
  measure : Program 1
  branch : Program 2
  accept : Program 2

namespace Plan
variable (P : Plan)

def engine (code : Term 2) : Engine := ⟨P.measure,P.branch,assembly code,P.accept⟩

def smaller (i x : Term n) := lower (.unary P.measure x)
  (.unary .succ (.unary P.measure (.binary P.branch i x)))

def valid (x c : Term n) := Formula.eq (.binary P.accept x c) .one

def offer (i x c : Term n) := Formula.imp (P.smaller i x) (P.valid (.binary P.branch i x) c)

def assumptions : List (Formula 2) := [.eq root (fst request),
  P.offer .one request last,P.offer .zero request first]

def stepLaw (r x a b c : Term n) := Formula.imp (P.offer .zero x a)
  (.imp (P.offer .one x b) (.imp (.eq r (fst x)) (P.valid x c)))

theorem subLaw (code : Term 2) (σ : Fin 2 → Term n) :
    (P.stepLaw root request first last code).subst σ =
    P.stepLaw (root.subst σ) (request.subst σ) (first.subst σ) (last.subst σ) (code.subst σ) := by
  simp only [stepLaw,offer,smaller,lower,valid,fst,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst_zero]

def moveOffer {u v : Term n} (e : Proof Δ (.eq u x)) (q : Proof Δ (.eq v c))
    (h : Proof Δ (P.offer i x c)) : Proof Δ (P.offer i u v) := by
  have arg := mapTwo P.branch (.refl i) e
  have sm : Proof (P.smaller i u :: Δ) (P.smaller i x) :=
    TreeScan.replaceBound (PRA.under _ (mapOne P.measure e))
      (PRA.under _ (mapOne .succ (mapOne P.measure arg))) assumeEq
  have r := (PRA.under (P.smaller i u) h).impElim sm
  exact .impIntro ((PRA.under _ (mapTwo P.accept arg q)).eqTrans r)

def localStep (code : Term 2) (checked : Proof P.assumptions (P.valid request code)) :
    (P.engine code).Local := by
  intro m Γ x a b l r
  have law : Proof [] (P.stepLaw root request first last code) :=
    .impIntro (.impIntro (.impIntro checked))
  have v := closed (Δ := Γ) (params x a b) law
  rw [subLaw] at v
  have f := current (Δ := Γ) x a b
  have h := v.impElim (P.moveOffer (i := .zero) f (firstEq x a b) l)
  have q := (h.impElim (P.moveOffer (i := .one) f (lastEq x a b) r)).impElim (rootEq x a b)
  exact (mapTwo P.accept f.symmEq (assembled code x a b)).eqTrans q

def run (code : Term 2) (x : Term n) := (P.engine code).run x

def correct (code : Term 2) (checked : Proof P.assumptions (P.valid request code)) (x : Term n) :
    Proof Δ (P.valid x (P.run code x)) :=
  (P.engine code).correct (P.localStep code checked) x

end Plan
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold