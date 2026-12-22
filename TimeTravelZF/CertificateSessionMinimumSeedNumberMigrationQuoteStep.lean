import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuote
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
variable {b : Program m} {s : Program (m+2)} {i : Term n} {xs : Fin m → Term n}

def vec (x : Term n) (xs : Fin m → Term n) : Fin (m+1) → Term n := Fin.cases x xs
def args (w g : Term n) (xs : Fin m → Term n) := vec w (vec g xs)
def params (m : Nat) (j : Fin m) : Term (m+2) := .var j.succ.succ
def goal (b : Program m) (s : Program (m+2)) (i : Term n) (xs : Fin m → Term n) :=
  result (.recNat b s) (vec i xs)

theorem numVec (i : Term n) (xs : Fin m → Term n) :
    nums (vec i xs) = vec (target i) (nums xs) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

def start (ctx : Proof Δ (envOk w g)) (hb : Works b) (s : Program (m+2)) (xs : Fin m → Term n) :
    Row Δ w g (goal b s .zero xs) := by
  have a := fixed ctx (numOk w xs) (Proof.equation (.recZero b s Term.var))
  have u := cast (chain ctx a (hb ctx xs)) (.refl _) (mapOne Target.numerals
    (Proof.equation (.recZero b s xs)).symmEq)
  let v := vec (Pattern.expr (nums xs) .zero) (nums xs)
  have e : ∀ j, Link Δ w g (nums (vec .zero xs) j) (v j) :=
    Fin.cases (cast (same ctx (numeralOk _ _)) (.refl _) (quoteZero (xs := nums xs)))
      (fun _ => same ctx (numeralOk _ _))
  have t : Link Δ w g (call (.recNat b s) v) (target (.app (.recNat b s) (vec .zero xs))) := by
    have eq : Pattern.expr (nums xs) (.app (.recNat b s) (Fin.cases .zero Term.var)) =
        call (.recNat b s) v := by
      simp only [call, Pattern.expr]
      congr 1
    rw [← eq]
    exact u
  exact (chain ctx (replaceAll ctx _ e) t).row

def advance (ctx : Proof Δ (envOk w g)) (hs : Works s)
    (r : Row Δ w g (goal b s i xs)) :
    Row Δ w g (goal b s (.unary .succ i) xs) := by
  let f := Program.recNat b s
  let a := Term.app f (vec i xs)
  let τ := vec i (vec a xs)
  let ρ := nums (vec i xs)
  let v := vec (target i) (vec (call f ρ) (nums xs))
  let u := vec (Pattern.expr ρ (.unary .succ (.var 0))) (nums xs)
  let t := fun j : Fin m => Term.var j.succ
  have law := fixed ctx (numOk w (vec i xs)) (Proof.equation (.recSucc b s t (.var 0)))
  have eq : Fin.cases (Term.var 0) t = Term.var := by funext j; exact Fin.cases rfl (fun _ => rfl) j
  rw [eq] at law
  have la : Link Δ w g (call f u) (call s v) := by
    have l : Pattern.expr ρ (.app f (Fin.cases (.unary .succ (.var 0)) t)) = call f u := by
      simp only [call,Pattern.expr]
      congr 1
    have h : Pattern.expr ρ (.app s (Fin.cases (.var 0) (Fin.cases (.app f Term.var) t))) = call s v := by
      simp only [call,Pattern.expr]
      congr 1
    rw [← l,← h]
    exact law
  have ih : Link Δ w g (call f ρ) (target a) :=
    ⟨callOk f (numOk _ _),numeralOk _ _,r⟩
  have e : ∀ j, Link Δ w g (v j) (nums τ j) :=
    Fin.cases (same ctx (numeralOk _ _)) (Fin.cases ih (fun _ => same ctx (numeralOk _ _)))
  have d : ∀ j, Link Δ w g (nums (vec (.unary .succ i) xs) j) (u j) :=
    Fin.cases (cast (same ctx (numeralOk _ _)) (.refl _) (numeralStep i))
      (fun _ => same ctx (numeralOk _ _))
  have q := chain ctx (replaceAll ctx f d)
    (chain ctx la (chain ctx (replaceAll ctx s e) (hs ctx τ)))
  exact (cast q (.refl _) (mapOne Target.numerals (Proof.equation (.recSucc b s xs i)).symmEq)).row

end Rec
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote