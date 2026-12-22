import TimeTravelZF.CertificateSessionMinimumGuards
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open AddressCode (ctxCode)
variable {n d : Nat} {Δ : List (Formula n)}


namespace Search

set_option maxHeartbeats 600000

def pull (φ : Program 1) (u : Program 2) : Program 2 :=
  u.apply₂ (.proj 0) (φ.apply₁ (.proj 1))

def pullEq (φ : Program 1) (u : Program 2) (x p : Term n) :
    Proof Δ (.eq (.binary (pull φ u) x p) (.binary u x (.unary φ p))) :=
  binaryComp u _ _ (slots x p) (.equation (.proj 0 _))
    (unaryComp φ _ _ (.equation (.proj 1 _)))

structure Reads (S T : Search d) (φ : Program 1) where
  base : S.base = T.base
  test : ∀ {j} {Γ : List (Formula j)} (x p : Term j),
    Proof Γ (.eq (.binary S.test x p) (.binary T.test x (.unary φ p)))
  take : ∀ {j} {Γ : List (Formula j)} (x p : Term j),
    Proof Γ (.eq (.binary S.take x p) (.binary T.take x (.unary φ p)))

def legacyReads (u : Term 1) (φ : Program 1) : Reads (legacy u) (legacy u) φ where
  base := rfl
  test x p := (unaryComp (Test.term u) (.proj 0) (slots x p)
    (.equation (.proj 0 _))).eqTrans (unaryComp (Test.term u) (.proj 0)
      (slots x (.unary φ p)) (.equation (.proj 0 _))).symmEq
  take x p := (constantAt (program (constNat 1 1)) (slots x p)).eqTrans
    (constantAt (program (constNat 1 1)) (slots x (.unary φ p))).symmEq

def pullReads (φ : Program 1) (f g : Program 2) :
    Reads (mk (.zero 3) (pull φ f) (pull φ g)) (mk (.zero 3) f g) φ :=
  ⟨rfl,pullEq φ f,pullEq φ g⟩

def safeMap {a b : Program 2} {x p q : Term n}
    (h : Proof Δ (.eq (.binary a x p) (.binary b x q))) (d : Nat) :
    Proof Δ (.eq (.binary (safe d a) x p) (.binary (safe d b) x q)) :=
  (safeEq d a x p).eqTrans ((mapThree RootCode.guardP
    (mapTwo Symbol.valid h (.refl _)) h (.refl _)).eqTrans (safeEq d b x q).symmEq)

def triple (x y z : Term n) : Fin 3 → Term n :=
  Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))

def selectRead (d : Nat) (x y z : Term n) :
    Proof Δ (.eq (.app (Test.term (GateCode.select d (.var 0) (.var 1) (.var 2))) (triple x y z))
      (GateCode.select d x y z)) := by
  have h := Test.termEq (Δ := Δ) (triple x y z) (GateCode.select d (.var 0) (.var 1) (.var 2))
  simp only [GateCode.select,GateCode.less,GateCode.threeArgs,GateCode.app,
    cons,Term.subst_binary,numberSubst,Term.subst] at h
  exact h

def selectMap (d : Nat) {x y z a b c : Term n}
    (l : Proof Δ (.eq x a)) (m : Proof Δ (.eq y b)) (r : Proof Δ (.eq z c)) :
    Proof Δ (.eq (GateCode.select d x y z) (GateCode.select d a b c)) :=
  (selectRead d x y z).symmEq.eqTrans ((mapThree
    (Test.term (GateCode.select d (.var 0) (.var 1) (.var 2))) l m r).eqTrans
      (selectRead d a b c))

variable {S T : Search d} {φ : Program 1}

def agrees (S T : Search d) (φ : Program 1) (xs p : Term n) :=
  Formula.eq (S.guarded.symbol xs p) (T.guarded.symbol xs (.unary φ p))

def Reads.equal (h : Reads S T φ) (xs p : Term n) : Proof Δ (agrees S T φ xs p) := by
  let c := Test.code (agrees S T φ (.var (n := 2) 0) (.var 1))
  have read : ∀ {j : Nat} (a z : Term j), Test.Reflects (slots a z) c (agrees S T φ a z) := by
    intro j a z
    have e : (agrees S T φ (.var (n := 2) 0) (.var 1)).subst (slots a z) =
        agrees S T φ a z := by
      simp only [agrees,symbol,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst]
      rfl
    rw [← e]
    exact Test.correct _ (.eq _ _)
  refine (read xs p).take (ListInduction.run c ?_ ?_ xs p)
  · intro j Γ z
    apply (read .zero z).give
    refine (S.guarded.nilEq z).eqTrans ?_
    change Proof Γ (.eq (.numeral (program S.base)) _)
    rw [h.base]
    exact (T.guarded.nilEq _).symmEq
  · intro j Γ x y z ih
    apply (read (cons x y) z).give
    exact (S.guarded.consEq x y z).eqTrans ((selectMap d
      (safeMap (h.test x z) d) (safeMap (h.take x z) d) ((read y z).take ih)).eqTrans
        (T.guarded.consEq x y _).symmEq)

def Reads.atSeed (h : Reads S T φ) (xs : Term n) {p b : Term n}
    (e : Proof Δ (.eq (.unary φ p) b)) :
    Proof Δ (.eq (S.guarded.symbol xs p) (T.guarded.symbol xs b)) :=
  (h.equal xs p).eqTrans (mapTwo T.guarded.machine (.refl _) e)

end Search
end TimeTravelZF.Arithmetic.Certificate.MinimumFold
