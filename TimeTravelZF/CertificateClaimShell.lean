import TimeTravelZF.CertificateSourceValue

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

def bindings (x : Term n) : Pattern.Slots n 3 := fun d =>
  Fin.cases (index 2 d) (Fin.cases (index 1 d) (Fin.cases (SourceProgram.value x) Fin.elim0))
def terms (A : Signed.Formula) (j : Nat) : Fin 3 → Term (j+3) :=
  Fin.cases (.var 2) (Fin.cases (.var 1) (Fin.cases (quoted Signed.Term.var A) Fin.elim0))
def shape : Formula 3 := compatible (sourceF (.var 0)) (.var 2)
def agrees : Formula 3 := agreement (frameOf (.var 0)) (.var 1) (sourceF (.var 0)) (.var 2)
def inner (w : Term n) := Term.unary .succ (.unary .succ (.unary .succ w))

def bindingsOk (w x : Term n) : Pattern.Valid Δ (inner w) (bindings x) := by
  intro d i
  have one : Proof Δ (lower (.unary .succ w) .one) :=
    withinOf ((succAdd .zero w).eqTrans (mapOne .succ (zeroAdd w)))
  have three := TreeScan.incBound (TreeScan.incBound one)
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · exact Pattern.indexOk (r := 2) three d
  · exact Pattern.indexOk (r := 1) (withinPrev three) d
  · exact SourceProgram.valueOk _ _

theorem bindingsMatch (A : Signed.Formula) (j : Nat) :
    Pattern.Matches (Fin.cases A.code Fin.elim0) (bindings (.var (n := 1) 0)) (terms A j) := by
  intro d i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k))) i
  · exact Pattern.indexEval _ (2 : Fin (j+3)) d
  · exact Pattern.indexEval _ (1 : Fin (j+3)) d
  · change _ = term (up (quoted Signed.Term.var A (n := j+3)) d)
    simp only [Pattern.up,NumericBridge.quoted,TreeScan.Library.Encode.val,Term.rename_binary,Term.rename_zero]
    exact SourceProgram.valueEq A (j+3+d)

def shell (x slots truth : Term n) :=
  cons (.numeral 5) (cons (.numeral 5) (Assembly.conj (Pattern.form (bindings x) shape)
    (Assembly.conj (Pattern.form (bindings x) agrees) (Assembly.conj slots (Assembly.neg truth)))))

def shellOk (x : Term n) (l : Proof Δ (well (inner w) a)) (r : Proof Δ (well (inner w) b)) :
    Proof Δ (well (.unary .succ w) (shell x a b)) :=
  exOk (exOk (andOk (Pattern.formProof (bindingsOk w x) shape)
    (andOk (Pattern.formProof (bindingsOk w x) agrees) (andOk l (negOk r)))))

def vars (A : Signed.Formula) (j : Nat) := Answers.vector A.arity (.var (n := j+3) 0)
def link (A : Signed.Formula) (j : Nat) := Provenance.slots (.var 1) (vars A j) A.arity
def truth (A : Signed.Formula) (j : Nat) := NumberTerms.formula (vars A j) A

theorem shapeEq (A : Signed.Formula) (j : Nat) :
    shape.subst (terms A j) = compatible (sourceF (.var 2)) (quoted Signed.Term.var A) := by
  simp only [shape,compatible,TreeScan.Travel.Inputs.Archive.Links.shape,
    TreeScan.Travel.Denials.rank,sourceF,TreeScan.Travel.fst,
    TreeScan.Travel.snd,Formula.subst,Term.subst_unary,Term.subst]
  rfl

theorem agreesEq (A : Signed.Formula) (j : Nat) :
    agrees.subst (terms A j) =
      agreement (frameOf (.var 2)) (.var 1) (sourceF (.var 2)) (quoted Signed.Term.var A) := by
  simp only [agrees,agreement,TreeScan.Library.Partial.Walk.code,TreeScan.Env.nums,frameOf,
    sourceF,TreeScan.Travel.fst,TreeScan.Travel.snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst]
  rfl

theorem shellEval (A : Signed.Formula) (j : Nat) {l r : Term 1}
    (hl : Pattern.eval (Fin.cases A.code Fin.elim0) l = formula (link A j))
    (hr : Pattern.eval (Fin.cases A.code Fin.elim0) r = formula (truth A j)) :
    Pattern.eval (Fin.cases A.code Fin.elim0) (shell (.var 0) l r) =
      formula (Provenance.claim A (.var (n := j+1) 0)) := by
  simp only [shell,Assembly.conj,Assembly.neg,arrow,Pattern.consEval,
    Pattern.formEval _ _ _ (bindingsMatch A j),shapeEq,agreesEq,hl,hr,Pattern.numeralEval]
  rfl

end TimeTravelZF.Arithmetic.Certificate.ClaimCode