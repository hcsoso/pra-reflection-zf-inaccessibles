import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainValid
import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterApply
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
set_option maxHeartbeats 130000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Volumes
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

def cell (a g b : Term n) := unaryCell 1 (push a .zero) (push a g) (lowered b)
def rule (p q : Program 3) := Internal.gate current
  (cellP 1 (Lowering.fixed 1 (nodeCode.apply₂ p (.zero 3))) TreeScan.contextP
    (lowerCode.apply₁ q) (.zero 3))
  (contextMember.apply₂ TreeScan.contextP p)
def test (x u v : Term n) :=
  let c := Term.unary contextOf x
  let t := unaryCell 1 (push u .zero) c (lowered v)
  Term.ternary .ifZero (.binary .sub x t)
    (.ternary .ifZero (.binary .sub t x) (.binary .contextMember c u) .zero) .zero

def expand (p q : Program 3) (σ : Fin 3 → Term n) :
    ArithmeticRow Δ (.eq (.app (rule p q) σ) (test (σ 0) (.app p σ) (.app q σ))) := by
  have i := ArithmeticRow.project (Δ := Δ) σ 0
  have c := ArithmeticRow.unaryApp contextOf i
  have one := ArithmeticRow.numeral (Δ := Δ) σ 1
  have zero := ArithmeticRow.numeral (Δ := Δ) σ 0
  have l := ArithmeticRow.refl (Δ := Δ) (.app p σ)
  have r := ArithmeticRow.refl (Δ := Δ) (.app q σ)
  have y := ArithmeticRow.binaryApp .nodeCode one (.binaryApp .nodeCode l zero)
  have t := ArithmeticRow.binaryApp .nodeCode (.binaryApp .pairCode one (.binaryApp .pairCode y c))
    (.binaryApp .pairCode (.unaryApp lowerCode r) zero)
  exact .ternaryApp .ifZero (.binaryApp .sub i t)
    (.ternaryApp .ifZero (.binaryApp .sub t i) (.binaryApp .contextMember c l) zero) zero

def law (x u v a g b : Term n) := Formula.imp (.eq x (cell a g b))
  (.imp (.eq u a) (.imp (.eq v b) (.eq (test x u v) .one)))

def pass (h : Proof Δ (.eq x (cell a g b))) (l : Proof Δ (.eq u a)) (r : Proof Δ (.eq v b)) :
    Proof Δ (.eq (test x u v) .one) := by
  have c := (contextEq (Δ := Δ) x).eqTrans ((ctxMap h).eqTrans (cellContext _ _ _ _ _))
  have k : Proof Δ (.eq (unaryCell 1 (push u .zero) (.unary contextOf x) (lowered v)) (cell a g b)) :=
    mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode l (.refl _))) c))
      (mapTwo .pairCode (mapOne lowerCode r) (.refl _))
  have le := (mapTwo .sub h k).eqTrans (diffSelf _)
  have ge := (mapTwo .sub k h).eqTrans (diffSelf _)
  exact (mapThree .ifZero le (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans
    ((mapThree .ifZero ge (.refl _) (.refl _)).eqTrans ((zeroBranch _ _).eqTrans
      ((mapTwo .contextMember c l).eqTrans (presentHead _ _)))))

def schema := law (.var (n := 6) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def checkedLaw : Proof [] schema :=
  .impIntro (.impIntro (.impIntro (pass (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

structure Room (S : Slot 2) : Prop where
  plain : ScanTable.LaunchCode.Plain S
  context : peak contextP < S.arity
  current : peak TreeScan.current < S.arity
  pair : peak .pairCode < S.arity
  node : peak .nodeCode < S.arity
  lower : peak lowerCode < S.arity
  member : peak .contextMember < S.arity
  law : Slot.formulaPeak schema < S.arity

def capacity : Capacity Room := by derive_capacity

def six (x y z a g b : Term n) : Fin 6 → Term n :=
  Fin.cases x (Fin.cases y (Fin.cases z (Safe.args3 a g b)))

def useRule (room : Room S) (p q : Program 3) (x y z a g b : Term n) :
    let σ := Safe.args3 x y z
    Procedure S [] (.imp (.eq x (cell a g b))
      (.imp (.eq (.app p σ) a) (.imp (.eq (.app q σ) b) (.eq (.app (rule p q) σ) .one)))) := by
  let σ := Safe.args3 x y z
  let τ := six x (.app p σ) (.app q σ) a g b
  have gt := room.plain.scan.wide
  refine .impIntro (.impIntro (.impIntro (.chainEq gt (.small gt (expand p q σ)) ?_)))
  have f := Procedure.fixed (slot := S)
    (Γ := Formula.eq (.app q σ) b :: Formula.eq (.app p σ) a :: Formula.eq x (cell a g b) :: [])
    τ checkedLaw room.law
  simp only [schema,law,cell,test,unaryCell,Stock.cellTerm,tagTerm,push,lowered,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst_ternary,
    Pattern.substNum,Term.subst] at f
  exact ((f.impElim (.logical (.premise (.succ (.succ .zero))))).impElim
    (.logical (.premise (.succ .zero)))).impElim (.logical (.premise .zero))

end Volumes
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
