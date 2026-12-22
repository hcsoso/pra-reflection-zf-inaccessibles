import TimeTravelZF.CertificateSessionMinimumSeedFieldRows
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement.ObjectWalk (DiagonalRead.accepts)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n : Nat} {Δ : List (Formula n)} {a b c e x y u v d r s t f g w m : Term n}
set_option maxHeartbeats 1100000

open Translation (split)
open Bounds (inTerm inAtom inForm)
open Descent (room)
open TermLink (standardTag binMove)
open SeedDescent.DepthFold (Check Blueprint Contract)

open TreeScan.Travel (fst snd)
variable {p : Term n}

theorem subGoal {j : Nat} (σ : Fin n → Term j) :
    (goal r t d x).subst σ = goal (r.subst σ) (t.subst σ) (d.subst σ) (x.subst σ) := by
  unfold goal tested
  rw [PathFold.Packed.Rename.plain]
  have e : (fun i => (args r t (translated x d) i).subst σ) =
      args (r.subst σ) (t.subst σ) (translated (x.subst σ) (d.subst σ)) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases (Term.subst_binary _ _ _ _) (fun j => Fin.elim0 j))) i
  rw [e]

def claim (m g r t d x p : Term n) :=
  let w := Term.unary .succ m
  Formula.imp (.conj (envOk w g) (.conj (expression w r) (expression w t)))
    (checked p w g (goal r t d x))

theorem subClaim {j : Nat} (σ : Fin n → Term j) :
    (claim m g r t d x p).subst σ =
    claim (m.subst σ) (g.subst σ) (r.subst σ) (t.subst σ) (d.subst σ) (x.subst σ) (p.subst σ) := by
  simp only [claim,Assembly.checked,seq,envOk,expression,subGoal,Formula.subst,Pattern.substCons,
    Term.subst_binary,Term.subst_unary,Term.subst_one]

def ctx (m : Term n) := fst (snd m)
def root (m : Term n) := fst (snd (snd m))
def arg (m : Term n) := snd (snd (snd m))
def atNode (atom : Bool) (x : Term n) := if atom then cons .zero x else x


def ready (m : Term n) :=
  let w := Term.unary .succ (fst m)
  Formula.conj (envOk w (ctx m)) (.conj (expression w (root m)) (expression w (arg m)))

def inputs (h : Proof Δ (ready m)) : Data Δ (fst m) (ctx m) (root m) (arg m) :=
  ⟨h.conjLeft,h.conjRight.conjLeft,h.conjRight.conjRight⟩

def skipTerm : Check := ⟨.eq (.var 0) (.var 0), .eq _ _⟩
def test (k : Bool) : Check where
  formula := claim (fst (.var 0)) (ctx (.var 0)) (root (.var 0)) (arg (.var 0))
    (.var 1) (atNode k (.var 2)) (.var 3)
  plain := .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _)

def contract : Contract := ⟨skipTerm,test true,test false⟩

theorem atTest (k : Bool) (m d x p : Term n) :
    (test k).accepts m d x p = claim (fst m) (ctx m) (root m) (arg m) d (atNode k x) p := by
  unfold Check.accepts test
  rw [subClaim]
  cases k <;> simp only [atNode,ite_true,ite_false,Bool.false_eq_true,ctx,root,arg,fst,snd,Term.subst_unary,Pattern.substCons,
    Term.subst_zero] <;> rfl

def obtainRow {k : Bool} (h : Proof Δ ((test k).accepts m d x p)) (r : Proof Δ (ready m)) :
    Row Δ (.unary .succ (fst m)) (ctx m) (goal (root m) (arg m) d (atNode k x)) := by
  rw [atTest] at h
  exact ⟨p,h.impElim r⟩

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
