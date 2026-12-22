import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteStep
import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Row pairMove)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Service (numeralStep)
set_option maxRecDepth 9000
set_option maxHeartbeats 300000
set_option pp.maxSteps 85
variable {n m r : Nat} {Δ : List (Formula n)} {w g x y z : Term n}

namespace Rec
variable {b : Program m} {s : Program (m+2)} {i p : Term n} {xs : Fin m → Term n}

def input (b : Program m) (s : Program (m+2)) (i p w g : Term n) (xs : Fin m → Term n) :=
  Formula.conj (envOk w g) (Assembly.checked p w g (goal b s i xs))

def base (hb : Works b) (s : Program (m+2)) :
    Row [envOk (.var (n := m+2) 0) (.var 1)] (.var 0) (.var 1) (goal b s .zero (params m)) :=
  start (.logical (.premise .zero)) hb s _

def more (b : Program m) (hs : Works s) :
    let t := fun j : Fin m => Term.var j.succ.succ.succ.succ
    Row [input b s (.var 0) (.var 1) (.var 2) (.var 3) t] (.var 2) (.var 3)
      (goal b s (.unary .succ (.var 0)) t) := by
  dsimp only
  exact advance (Proof.logical (.premise .zero)).conjLeft hs
    ⟨_,(Proof.logical (.premise .zero)).conjRight⟩

variable (hb : Works b) (hs : Works s)

def machine := Program.recNat (base hb s).programOf (more b hs).programOf
def build (i w g : Term n) (xs : Fin m → Term n) :=
  Term.app (machine hb hs) (vec i (args w g xs))
def valid (i w g : Term n) (xs : Fin m → Term n) :=
  Assembly.checked (build hb hs i w g xs) w g (goal b s i xs)

theorem vecSub (σ : Fin n → Term r) :
    (fun j => (vec i xs j).subst σ) = vec (i.subst σ) (fun j => (xs j).subst σ) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

theorem goalSub (σ : Fin n → Term r) :
    (goal b s i xs).subst σ = goal b s (i.subst σ) (fun j => (xs j).subst σ) := by
  have e : (fun j => (nums (vec i xs) j).subst σ) =
      nums (vec (i.subst σ) (fun j => (xs j).subst σ)) := by
    funext j
    simp only [nums,SourceProgram.Checked.AllowanceRead.target,Term.subst_unary]
    rw [congrFun (vecSub (i := i) (xs := xs) σ) j]
  simp only [goal,result,equals,cons,call,Pattern.substExpr,e,SourceProgram.Checked.AllowanceRead.target,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst,vecSub]

theorem checkSub (σ : Fin n → Term r) :
    (Assembly.checked p w g (goal b s i xs)).subst σ =
      Assembly.checked (p.subst σ) (w.subst σ) (g.subst σ)
        (goal b s (i.subst σ) (fun j => (xs j).subst σ)) := by
  simp only [Assembly.checked,seq,cons,Formula.subst,Term.subst_binary,Term.subst_unary,goalSub]

theorem validSub (σ : Fin n → Term r) :
    (valid hb hs i w g xs).subst σ =
      valid hb hs (i.subst σ) (w.subst σ) (g.subst σ) (fun j => (xs j).subst σ) := by
  unfold valid
  rw [checkSub]
  simp only [build,args,Term.subst,vecSub]

def baseValid (ctx : Proof Δ (envOk w g)) (xs : Fin m → Term n) :
    Proof Δ (valid hb hs .zero w g xs) := by
  let σ := args w g xs
  have h := (base hb s).runAt σ (Δ := Δ) (by
    simp only [envOk,Formula.subst,Term.subst_binary,Term.subst_one]; exact ctx)
  rw [goalSub,Term.subst_zero] at h
  exact (mapOne (course Base.proofStep) (.equation (.recZero (base hb s).programOf
    (more b hs).programOf σ))).eqTrans h

def stepValid (ctx : Proof Δ (envOk w g)) (v : Proof Δ (valid hb hs i w g xs)) :
    Proof Δ (valid hb hs (.unary .succ i) w g xs) := by
  let σ := args w g xs
  let τ := vec i (vec (build hb hs i w g xs) σ)
  have h := (more b hs).runAt τ (Δ := Δ) (by
    simp only [input,Formula.subst,checkSub,envOk,Term.subst_binary,Term.subst_one]
    exact .conjIntro ctx v)
  rw [goalSub,Term.subst_unary] at h
  exact (mapOne (course Base.proofStep) (.equation (.recSucc (base hb s).programOf
    (more b hs).programOf σ i))).eqTrans h

end Rec
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote