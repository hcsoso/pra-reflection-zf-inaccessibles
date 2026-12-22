import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainThrough
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberAgreeBundle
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
set_option maxHeartbeats 450000


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Template (Row)
open TreeScan Lowering
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Numerics
variable {S : Slot 2} {p q : Program 3} {x y z a g b u v : Term n}
variable {Γ : List (Formula 2)} {W G X Y Z A B C U V : Term 2}
set_option pp.maxSteps 120

open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (Ready)
open ScanTable.LaunchCode.ForEngine.Outer.Evaluation (applyZero)
open SourceProgram.Checked (run runOk)
open RootCut (four)
open Safe (probe probeOk)
open Links (added denied cutRead)
open Carry (read wide number)

open Dynamic.Session.PhysicalLaunch.NumberSite
open TreeScan.Travel.Agreement
open TreeScan.Travel.Inputs
open Transfer
open Script.Scan (tl hd)
open TreeScan.Travel (mem memTail memHead)
open Links (minus has)
open Fabric.Agree.Rule (applyAt)
open DynamicSite (Bound wide safe)
open DynamicSite.Callback (production localSlot localGood boundAt)
variable {s t : DynamicSite} {i j k : Nat} {d : Term n}
variable {D N I F : Term 2}


def deny (a : Term n) := tagTerm 8 (tagTerm 11 a)
def check (x y u v : Term n) :=
  Formula.conj (.eq x (unaryCell 9 (.binary .pairCode u (Literal.numeral (Literal.read x))) y
    (clashCell v (deniedCtx v y))))
    (.conj (mem y (deny u)) (mem y v))

def law (x a b i g u v : Term n) :=
  Formula.imp (.eq x (ChainCode.left a b i g)) (.imp (.eq u a)
    (.imp (.eq v b) (.imp (mem g (deny a)) (check x (TreeScan.ctx x) u v))))

def geometry (e : Proof Δ (.eq x (ChainCode.left a b d g))) :
    Proof Δ (.eq (TreeScan.ctx x) (push b g)) :=
  (ctxMap e).eqTrans (cellContext _ _ _ _ _)

def recover (e : Proof Δ (.eq x (ChainCode.left a b d g))) :
    Proof Δ (.eq (Literal.read x) d) := by
  have h : Proof Δ (.eq (TreeScan.argument x) (.binary .pairCode a (Literal.numeral d))) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode (mapOne .leftCode
      (mapOne .pred e)))))).eqTrans (cellArgument _ _ _ _ _ _)
  exact (mapTwo numberAt (.refl _) ((mapOne .rightCode h).eqTrans
    (pairFields.right _ _))).eqTrans (Literal.atFrame _ _)

def pass (e : Proof Δ (.eq x (ChainCode.left a b d g))) (l : Proof Δ (.eq u a))
    (r : Proof Δ (.eq v b)) (h : Proof Δ (mem g (deny a))) :
    Proof Δ (check x (TreeScan.ctx x) u v) := by
  have c := geometry e
  have p := mapTwo .pairCode l (mapOne Literal.program (recover e))
  have ch := mapTwo .nodeCode (mapTwo .nodeCode (.refl (.numeral 8)) r) c
  have z : Proof Δ (.eq (clashCell v (deniedCtx v (TreeScan.ctx x)))
      (clashCell b (deniedCtx b (push b g)))) :=
    mapTwo .nodeCode (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .nodeCode (.refl _) r) ch)) (.refl _)
  have a₁ := mapTwo .nodeCode (.refl (.numeral 9)) p
  refine .conjIntro (e.eqTrans (Proof.symmEq (mapTwo .nodeCode
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode a₁ c)) (mapTwo .pairCode z (.refl _))))) ?_
  exact .conjIntro ((mapTwo Lists.member c (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) l))).eqTrans (memTail _ h))
    ((mapTwo Lists.member c r).eqTrans (memHead _ _))

def schema := law (.var (n := 7) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
def lawProof : Proof [] schema :=
  .impIntro (.impIntro (.impIntro (.impIntro
    (pass (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))))

def seven (x a b d g u v : Term n) : Fin 7 → Term n :=
  Fin.cases x (Fin.cases a (Fin.cases b (Fin.cases d (args3 g u v))))

def atInputs (room : Slot.formulaPeak schema < S.arity) (x a b d g u v : Term n) :
    Procedure S Δ (law x a b d g u v) := by
  have f := Procedure.fixed (Γ := Δ) (slot := S) (seven x a b d g u v) lawProof room
  simp only [schema,law,check,ChainCode.left,Literal.read,TreeScan.argument,tl,instr,TreeScan.fields,hd,
    unaryCell,Stock.cellTerm,tagTerm,TreeScan.Travel.mem,deny,clashCell,deniedCtx,TreeScan.push,Formula.subst,
    TreeScan.ctx,Literal.numeral,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,
    Pattern.substNum,Term.subst] at f
  exact f

def introRule (gt : 3 < S.arity) (room : Slot.formulaPeak schema < S.arity)
    (s : DynamicSite) (x y z a b d g : Term n) :
    Procedure S [] (.imp (.eq x (ChainCode.left a b d g)) (.imp (.eq (s.headAt x) a)
      (.imp (.eq (s.body x) b) (.imp (mem g (deny a)) (.eq (.ternary s.test x y z) .one))))) := by
  let Γ := mem g (deny a) :: Formula.eq (s.body x) b :: Formula.eq (s.headAt x) a ::
    Formula.eq x (ChainCode.left a b d g) :: []
  let τ := Scan.slots x (TreeScan.ctx x)
  have free : QuantifierFree (s.accepts (.var (n := 2) 0) (.var 1)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  have read := (Gates.reflect (slot := S) (Δ := Γ) gt τ _ (Test.plainOf free)).conjLeft
  have sub : (s.accepts (.var 0) (.var 1)).subst τ = check x (TreeScan.ctx x) (s.headAt x) (s.body x) := by
    simp only [DynamicSite.accepts,DynamicSite.body,DynamicSite.headAt,DynamicSite.goal,
      Literal.read,TreeScan.argument,tl,instr,TreeScan.fields,hd,unaryCell,Stock.cellTerm,tagTerm,
      TreeScan.Travel.mem,TreeScan.Travel.Exit.neg,clashCell,deniedCtx,TreeScan.push,Formula.subst,TreeScan.Travel.pair,Literal.numeral,
      Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Pattern.substNum]
    rfl
  rw [sub] at read
  let p := atInputs (Δ := Γ) room x a b d g (s.headAt x) (s.body x)
  have f := (((p.impElim (.logical (.premise (.succ (.succ (.succ .zero)))))).impElim
    (.logical (.premise (.succ (.succ .zero))))).impElim (.logical (.premise (.succ .zero)))).impElim
    (.logical (.premise .zero))
  exact .impIntro (.impIntro (.impIntro (.impIntro
    (.chainEq gt (.small gt (s.witness x y z)) (read.impElim f)))))

end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
