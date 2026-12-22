import TimeTravelZF.CertificateScanTableQuote

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Lowering TreeScan.Travel.Inputs.Archive
namespace FixedBook
variable (e : Index.Idx)

def child : Term n := TreeScan.lowered (ClosedUse.raw (Index.entry e).closed)
def item : Term n := ClosedUse.form (Index.entry e).bad
def listRule := Index.lookup Index.entries

def premise (y z : Term n) :=
  quoteFacts listRule (child e) (TreeScan.push (item e) .zero) y z

def premiseProof (y z : Term n) : Proof [] (premise e y z) :=
  .conjIntro (Library.lowerLive _) (.conjIntro
    ((lowerContext _).eqTrans (ClosedUse.rawCtx (Index.entry e).closed))
    (Index.intro Index.entries (e,[]) y z ((Index.listed e []).mpr (Library.rootPath _)) (.refl _)))

def parse (x g y z : Term n) :=
  Formula.imp (Dynamic.Session.UnaryRead.readAt (ClosedUse.rule (Index.entry e).closed) x g y z)
    (.conj (.eq x (ClosedUse.cell (Index.entry e).closed g)) (TreeScan.present g (item e)))

def parseProof (x g y z : Term n) : Proof [] (parse e x g y z) := by
  let A := Dynamic.Session.UnaryRead.readAt (ClosedUse.rule (Index.entry e).closed) x g y z
  have h : Proof [A] A := .logical (.premise .zero)
  exact .impIntro ((ClosedUse.test (Index.entry e).closed x g y z (.conjLeft h)).elim (.conjRight h))

def law (σ : Fin 4 → Term n) :=
  Formula.conj (premise e (σ 2) (σ 3)) (parse e (σ 0) (σ 1) (σ 2) (σ 3))

def proof (σ : Fin 4 → Term n) : Proof [] (law e σ) :=
  .conjIntro (premiseProof e _ _) (parseProof e _ _ _ _)

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 4 → Term n) : (law e Term.var).subst σ = law e σ := by
  simp only [law,premise,quoteFacts,nonzeroTerm,Formula.neg,child,item,parse,Dynamic.Session.UnaryRead.readAt,
    ClosedUse.cell,ClosedUse.raw,ClosedUse.form,TreeScan.push,TreeScan.present,TreeScan.lowered,
    unaryCell,Stock.cellTerm,tagTerm,TreeScan.ctx,TreeScan.fields,hd,Formula.subst,Term.subst_ternary,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst,
    Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]
  all_goals rfl

def instantiate (bound : Slot.formulaPeak (law e Term.var) < slot.arity) (x g y z : Term n) :
    Procedure slot Δ (law e (Fin.cases x (input g y z))) := by
  rw [← lawSub]
  exact .fixed _ (proof e _) bound

def checked (space : Space slot) (bound : Slot.formulaPeak (law e Term.var) < slot.arity)
    (q b : Program 3) : Procedure slot Δ
      (TreeScan.provesAt (overlay (overlay q listRule) b) (child e) (TreeScan.push (item e) .zero)) := by
  apply promote space b
  apply quoted space q listRule
  exact (instantiate e bound .zero .zero _ _).conjLeft

end FixedBook

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
