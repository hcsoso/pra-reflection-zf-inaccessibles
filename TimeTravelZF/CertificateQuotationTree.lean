import TimeTravelZF.CertificateQuotation

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Quotation
open Program Stopping Coding Indexed Scan.MP
open Aux Aux.Replay Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Source.Quote (lit mk num form op contextP addr)
open Lowering (cellP)

set_option maxHeartbeats 120000

theorem tagged {a : Program 2} (i : Nat) (h : correct a) :
    correct (Lowering.fixed i a) := nodeApp (literal i) h

theorem tuple {a b : Program 2} (ha : correct a) (hb : correct b) :
    correct (mk a b) := pairApp ha hb

theorem pureFormula (A : ZF.Formula) : correct (fixedZF 2 A) := by
  induction A with
  | eq i j => exact nodeApp (literal 0) (pairApp (literal i) (literal j))
  | mem i j => exact nodeApp (literal 1) (pairApp (literal i) (literal j))
  | neg A ih => exact nodeApp (literal 2) ih
  | conj A B ha hb => exact nodeApp (literal 3) (pairApp ha hb)
  | ex A ih => exact nodeApp (literal 4) ih

theorem number (i : Num) : correct (num i) := by
  induction i <;> rw [num] <;> with_reducible apply tagged <;>
    with_reducible first | assumption | exact literal _ | apply tuple <;> assumption

theorem formula (A : F) : correct (form A) := by
  induction A <;> rw [form] <;> apply tagged <;>
    with_reducible first
    | assumption
    | exact literal _
    | apply tuple <;> first | assumption | exact literal _ | exact number _

theorem context (Γ : Ctx) : correct (contextP Γ) := by
  induction Γ with
  | nil => exact literal _
  | cons A Γ ih => exact nodeApp (formula A) ih

theorem instruction (t : Tree) : correct (op t) := by
  cases t <;> rw [op] <;> apply tagged
  all_goals
    with_reducible repeat' first
      | apply tuple
      | exact literal _
      | exact formula _
      | exact number _
      | exact pureFormula _
      | exact context _

theorem cell (i : Nat) (t : Tree) (Γ : Ctx) {a b : Program 2}
    (l : correct a) (r : correct b) :
    correct (cellP i (op t) (contextP Γ) a b) :=
  nodeApp (pairApp (literal i) (pairApp (instruction t) (context Γ))) (pairApp l r)

theorem tree (t : Tree) (Γ : Ctx) : correct (addr t Γ) := by
  have z := literal 0
  induction t generalizing Γ <;> simp only [addr,cell, *]

theorem decode (t : Tree) (Γ : Ctx) :
    read (program (addr t Γ)) = address t Γ :=
  (tree t Γ (two 0 0)).trans (Source.Quote.eval_addr t Γ _)

def lowered : Program 1 := lowerCode.apply₁ ((scan step).apply₂ (.proj 0) (.zero 1))

theorem loweredEq (t : Tree) (Γ : Ctx) :
    lowered.eval (Fin.cases (program (addr t Γ)) Fin.elim0) =
      address (Aux.Replay.lower t Γ) Γ := by
  change lowerCode.eval (Fin.cases (read (program (addr t Γ))) Fin.elim0) = _
  rw [decode,eval_lowerCode]

end TimeTravelZF.Arithmetic.Certificate.Quotation