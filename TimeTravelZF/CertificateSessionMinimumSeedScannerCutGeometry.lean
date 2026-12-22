import TimeTravelZF.CertificateSessionMinimumSeedScannerReader
import TimeTravelZF.CertificateSessionMinimumSeedScannerTupleValid
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Coding Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Pattern (Slots Matches eval up)
open Template.Standard (Admissible)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SeedInput
variable {n m r : Nat} {Δ : List (Formula n)}
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TreeScan (provesAt cutCell push deniedCtx cutRule)
open Script.Scan (nonzeroTerm liveEq)
open ScanTable
open Template (Row)
open Dynamic.Session.UnaryRead (evaluate)
namespace Cut
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

def fixed (a g l t : Term n) :=
  let x := cutCell a g l t
  Formula.conj (nonzeroTerm x) (.conj (.eq (TreeScan.ctx x) g)
    (.conj (.eq (TreeScan.lhs x) l) (.conj (.eq (TreeScan.rhs x) t)
      (.imp (.eq (TreeScan.ctx l) (push a g)) (.imp (.eq (TreeScan.ctx t) (deniedCtx a g))
        (.eq (.ternary cutRule x .one .one) .one))))))

def fixedProof (a g l t : Term n) : Proof [] (fixed a g l t) := by
  let x := cutCell a g l t
  refine .conjIntro (liveEq (nodeEq _ _).symmEq (.succNotZero _)) (.conjIntro
    (TreeScan.cellContext _ _ _ _ _) (.conjIntro (TreeScan.cellLeft _ _ _ _ _)
      (.conjIntro (TreeScan.cellRight _ _ _ _ _) (.impIntro (.impIntro ?_)))))
  exact (TreeScan.cutTest x a g l t .one .one (TreeScan.cellArgument _ _ _ _ _ _)
    (TreeScan.cellContext _ _ _ _ _) (TreeScan.cellLeft _ _ _ _ _) (TreeScan.cellRight _ _ _ _ _)).intro
    (.conjIntro (.refl _) (.conjIntro (.logical (.premise (.succ .zero)))
      (.conjIntro (.logical (.premise .zero)) (.conjIntro (.refl _) (.refl _)))))

def fixedLaw := fixed (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
def staticCell := cutCell (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
def leftCtx := push (.var (n := 4) 0) (.var 1)
def rightCtx := deniedCtx (.var (n := 4) 0) (.var 1)

structure Fits (s : Slot 2) : Prop where
  gate : Bridge.GateFits s
  space : Space s
  bound : Slot.formulaPeak fixedLaw < s.arity
  term : Slot.termPeak staticCell < s.arity
  left : Slot.termPeak leftCtx < s.arity
  right : Slot.termPeak rightCtx < s.arity

def capacity : Capacity Fits := by derive_capacity

def recover (r : Fits S) (h : Procedure S Δ (provesAt q x g)) :
    Procedure S Δ (.conj (.eq (TreeScan.ctx x) g) (TreeScan.accepted q x)) :=
  (dataAt r.space x g (.unary (TreeScan.scan q) x)).conjLeft.impElim
    (.chainEq r.space.wide (.small r.space.wide (evaluate q x g).symmEq) h)

def fixedAt (r : Fits S) : {Ξ : List (Formula 4)} → Procedure S Ξ fixedLaw := by
  intro Ξ
  have e := Procedure.fixed (slot := S) (Γ := Ξ) (Term.var (n := 4)) (fixedProof _ _ _ _) r.bound
  simp only [fixed,nonzeroTerm,Formula.neg,Formula.subst,
    Transfer.Specialize.identity] at e
  exact e
end Cut
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
