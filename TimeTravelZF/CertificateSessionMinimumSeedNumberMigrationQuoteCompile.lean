import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteMachine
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

def inductionRow {b : Program m} {s : Program (m+2)} (hb : Works b) (hs : Works s)
    (ctx : Proof Δ (envOk w g)) (i : Term n) (xs : Fin m → Term n) :
    Row Δ w g (goal b s i xs) := by
  let A := Formula.imp (envOk (rise w) (rise g))
    (valid hb hs (.var 0) (rise w) (rise g) (fun j => rise (xs j)))
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,Formula.subst,envOk,Term.subst_binary,Term.subst_one,
        validSub,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (baseValid hb hs (.logical (.premise .zero)) _)
    · simp only [A,atSuccessor,Formula.subst,envOk,Term.subst_binary,Term.subst_one,
        validSub,stepRise,Term.subst,Fin.cases_zero]
      refine .impIntro (.impIntro ?_)
      have hyp : Proof (envOk (rise w) (rise g) :: A :: Δ.map Formula.weaken) A :=
        .logical (.premise (.succ .zero))
      exact stepValid hb hs (.logical (.premise .zero)) (hyp.impElim (.logical (.premise .zero)))
  have e := Proof.allElim i all
  simp only [A,Formula.instantiate,Formula.subst,envOk,Term.subst_binary,Term.subst_one,
    validSub,dropRise,Term.subst,Fin.cases_zero] at e
  exact ⟨_,e.impElim ctx⟩

def recur {b : Program m} {s : Program (m+2)} (hb : Works b) (hs : Works s) :
    Works (.recNat b s) := by
  intro n Δ w g ctx xs
  refine ⟨callOk _ (numOk _ _),numeralOk _ _,?_⟩
  have e : xs = vec (xs 0) (fun j => xs j.succ) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [e]
  exact inductionRow hb hs ctx _ _

end Rec

mutual
  def compile : {m : Nat} → (f : Program m) → Works f
    | _, .zero m => zero m
    | _, .succ => successor
    | _, .proj i => project i
    | _, .comp f a => compose f a (compile f) (compileArgs a)
    | _, .recNat b s => Rec.recur (compile b) (compile s)

  def compileArgs : {r m : Nat} → (a : Arguments r m) → Each a
    | _, _, .nil => fun _ _ i => Fin.elim0 i
    | _, _, .cons f a => fun ctx xs i => Fin.cases (compile f ctx xs) (compileArgs a ctx xs) i
end
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Quote