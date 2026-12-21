import TimeTravelZF.CertificatePackedLayout
import TimeTravelZF.CertificateCeilingHeader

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

namespace Vector
variable {m j : Nat}
set_option maxHeartbeats 1800000

open AnswerCode (head rest)
open AnswerCode.Route.Enumeration (extent position)
open AnswerCode.Route.Plan (catalogue sizeOfList)
open Admission.Verify.Ceiling (physicalAt)
open Script.Scan (nonzeroTerm scopeValue)
variable {k : Nat} {v : Fin 23 → Term n}

def header (k : Nat) (r input : Term n) :=
  (physicalAt k (.var 1)).subst (Scan.slots r input)

theorem headerAt (k : Nat) (input : Term 2) :
    header k (.var 0) input = physicalAt k input := by
  unfold header physicalAt
  rw [Pattern.substExpr]
  apply congrArg (fun xs => Pattern.expr xs (Admission.Verify.Ceiling.physical k))
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)) j
  · simp only [Admission.Verify.Ceiling.roots,Admission.Verify.Ceiling.price,
      AnswerCode.Route.Service.rootWidth,AnswerCode.Route.Service.source,head,rest,
      SourceProgram.Checked.AllowanceRead.call,SourceProgram.Checked.AllowanceRead.input,
      appCode,cons,Fin.cases_zero,Term.subst_unary,Term.subst_binary,Term.subst_one,
      Term.subst_zero,Term.subst]
    rfl
  · rfl

def guard (k : Nat) (v : Fin 23 → Term n) :=
  Formula.conj (Uniform.admissible (head (v 0)) (rest (v 0)))
    (.conj (envOk (v 2) (v 3))
    (.conj (expression (v 2) (v 4))
    (.conj (.eq (bank v 0) (header k (v 0) (v 4)))
    (.conj (expressions (v 2) (bank v))
    (.conj (expressions (v 2) (tail v))
    (.conj (expression (v 2) (v 6))
    (.conj (Bounds.inForm (v 7) (v 1))
      (AnswerCode.Route.Enumeration.position (catalogue (rest (v 0))) (v 5) (v 1)))))))))

def schema (k : Nat) := guard k (Term.var (n := 23))
theorem freeGuard (k : Nat) : QuantifierFree (schema k) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (freeExpressions _ _) (.conj (freeExpressions _ _) (.conj (.eq _ _)
      (.conj (.imp (.eq _ _) .falsum) (.eq _ _))))))))

theorem subGuard (k : Nat) (v : Fin 23 → Term n) :
    (schema k).subst v = guard k v := by
  simp only [schema,guard,Uniform.admissible,envOk,expression,header,
    AnswerCode.Route.Compiler.Layout.templateSub,subExpressions,bank,tail,
    AnswerCode.Route.Enumeration.position,AnswerCode.Route.Enumeration.after,
    TreeScan.Travel.drop,TreeScan.Travel.cat,extent,sizeOfList,catalogue,head,rest,
    Bounds.inForm,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,scopeValue,Formula.neg,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def transfer {u : Fin 23 → Term n} (eq : Equal Δ v u) (h : Proof Δ (guard k v)) :
    Proof Δ (guard k u) := by
  rw [← subGuard] at h ⊢
  exact eq.formula (freeGuard k) h

def guardCode (k : Nat) := guardFor (schema k)

def validated (h : Proof Δ (guard k v)) :
    Proof Δ (.eq (.unary (guardCode k) (pack v)) .one) := by
  apply admit (freeGuard k)
  rw [subGuard]
  exact h

def tested (h : Proof Δ (.eq (.unary (guardCode k) x) .one)) :
    Proof Δ (guard k (read x 23)) := by
  rw [← subGuard]
  exact inspect (freeGuard k) _ h

end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold