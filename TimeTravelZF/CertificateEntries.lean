import TimeTravelZF.CertificateCredit

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AnswerCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
variable {n : Nat} {Δ : List (Formula n)} {w a b x y p i : Term n}

open Indexed (X W fetch scan atKey evalScan)
open Target (choose previous previousL previousR choice cEq pairEq wrapEq)
def entry (e : Answers.Entry) := node (if e.sign then 1 else 0) e.body.code
def branch :=
  let both := Lists.append.apply₂ (fetch Target.l W) (fetch Target.r W)
  choose 0 (Target.c 0) (choose 2 both (fetch Target.raw W))
def step := Target.pair (Target.wrapP 1 X) (Target.pair (Target.wrapP 0 X) branch)
def entries := (scan step).apply₂ (.proj 0 : Program 1) (.zero 1)
def rows (e : Nat) := atKey step e 0

theorem unpack (j x : Nat) :
    rows (node j x) = node (node 1 (node j x)) (node (node 0 (node j x))
      (if j = 0 then 0 else if j = 2 then Lists.append.eval (two (rows (unpair x).1)
        (rows (unpair x).2)) else rows x)) := by
  obtain ⟨u,v,rfl⟩ : ∃ u v, x = Coding.pair u v := ⟨_,_,(pair_unpair _).symm⟩
  unfold rows
  rw [evalScan]
  change (Target.pair _ (Target.pair _ branch)).eval (Indexed.env step _ _) = _
  rw [pairEq,pairEq,wrapEq,wrapEq,Indexed.source,branch,choice,choice,cEq,
    app₂,previousL,previousR,previous,unpair_pair]

theorem enumerate (A : Signed.Formula) : rows A.code = listCode entry (Answers.table A) := by
  induction A with
  | atom a => rw [Signed.Formula.code,unpack,Answers.table]; rfl
  | neg a ih => rw [Signed.Formula.code,unpack,ih,Answers.table]; rfl
  | conj a b l r =>
    rw [Signed.Formula.code,unpack,unpair_pair,l,r,Lists.eval_append,Answers.table]
    rfl
  | ex a ih => rw [Signed.Formula.code,unpack,ih,Answers.table]; rfl

theorem entriesEq (A : Signed.Formula) :
    entries.eval (Fin.cases A.code Fin.elim0) = listCode entry (Answers.table A) :=
  enumerate A

end TimeTravelZF.Arithmetic.Certificate.AnswerCode