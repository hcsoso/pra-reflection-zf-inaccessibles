import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineRise
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
open Program PRLogic PRA Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open TreeScan TreeScan.Travel Script.Scan
open Parameter.ScanTable
open Parameter.ScanTable.Lift (rises)
open Dynamic.Session.Prune (branch)
open Transfer Aux Aux.Replay
set_option maxRecDepth 9000
set_option maxHeartbeats 400000
set_option pp.maxSteps 120
variable {n : Nat} {Δ : List (Formula n)} {S : Slot 2}
variable {p q r s t u : Program 3} {x y z : Term n}

def book (b : Book) : Local (ClosedUse.rule b.closed) (ClosedUse.rule b.closed) :=
  fixed (FixedLookup.ignore (.impIntro ((ClosedUse.test b.closed _ _ _ _ (.refl _)).intro
    ((ClosedUse.test b.closed _ _ _ _ (.refl _)).elim assumeEq))))

def shelves (h : Local p q) (bs : List Book) :
    Local (Transfer.extend p bs) (Transfer.extend q bs) := by
  match bs with
  | [] => exact h
  | b :: bs => exact (book b).both (shelves h bs)

def basic (p : Program 3) : Local (Reader.basic (.zero 3)) (Reader.basic p) :=
  (fixed (p := TreeScan.witnessRule) (Lift.unary 6 _ _ _ _ _ _ _)).both
    ((fixed (p := TreeScan.unpackRule) (Lift.unary 3 _ _ _ _ _ _ _)).both
      ((fixed (p := TreeScan.Keep.rule 2) (Lift.keep 2 _ _ _ _ _)).both (empty p)))

def steps (h : Local p q) : Local (Literal.steps p) (Literal.steps q) :=
  (fixed (p := Literal.rule Literal.successorBody) (FixedLookup.ignore (FixedLookup.successor _ _ _ _ _))).both
    ((fixed (p := TreeScan.Inst.rule) (FixedLookup.inst _ _ _ _ _)).both
      ((fixed (p := TreeScan.splitRule) (FixedLookup.ignore (FixedLookup.split _ _ _ _ _))).both
        ((fixed (p := TreeScan.cutRule) (Lift.cut _ _ _ _ _)).both
          ((fixed (p := TreeScan.clashRule) (FixedLookup.ignore (FixedLookup.clash _ _ _ _ _))).both h))))

def reader (p : Program 3) : Local (Reader.scanner (.zero 3)) (Reader.scanner p) :=
  shelves (steps (basic p)) transferBooks

def children (x : Term n) :=
  Formula.imp (nonzeroTerm x) (.conj (Internal.lower x (.unary .succ (TreeScan.lhs x)))
    (Internal.lower x (.unary .succ (TreeScan.rhs x))))

def childProof (x : Term n) : Proof [] (children x) := by
  let l := TreeScan.lhs x
  let r := TreeScan.rhs x
  have h : Proof [nonzeroTerm x] (nonzeroTerm x) := .logical (.premise .zero)
  have outer := (TreeScan.rebuild h).symmEq.eqTrans (nodeRightGap (hd x) (.binary .pairCode l r))
  have left := TreeScan.descend outer ((nodeEq l r).symmEq.eqTrans (nodeGap l r))
  have right := TreeScan.descend outer ((nodeEq l r).symmEq.eqTrans (nodeRightGap l r))
  exact .impIntro (.conjIntro (withinOf ((addComm _ _).eqTrans left.symmEq))
    (withinOf ((addComm _ _).eqTrans right.symmEq)))

def childAt (bound : Slot.formulaPeak (children (.var (n := 1) 0)) < S.arity) (x : Term n) :
    Procedure S Δ (children x) := by
  have p : Procedure S Δ ((children (.var (n := 1) 0)).subst (fun _ => x)) :=
    .fixed _ (childProof _) bound
  simp only [children,nonzeroTerm,Formula.neg,Internal.lower,TreeScan.lhs,TreeScan.rhs,tl,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at p
  exact p

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner.Rise
