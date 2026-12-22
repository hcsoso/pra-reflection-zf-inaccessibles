import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainRead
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
open TreeScan Lowering TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open ScannerCode (fixedP)
open Safe (args3 hit apply3)
open Slot (compiled peak)
open ScanTable
namespace Volumes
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


def rawTree (x : Term n) := Pattern.expr (fun _ : Fin 1 => x) (lowered (.var 0))
def tree (u : Term 2) := rawTree (run (OpenCode.assemble u))

def widthCell {w c d : Term n} (ctx : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hc : Proof Δ (expression w c))
    (hb : Proof Δ (expression w b)) (hd : Proof Δ (expression w d))
    (h : Row Δ w g (wide (rawTree b) d)) :
    Row Δ w g (wide (aux a c b) d) := by
  let v := four a c b d
  have ok : ∀ i, Proof Δ (expression w (v i)) :=
    Fin.cases ha (Fin.cases hc (Fin.cases hb (Fin.cases hd (fun j => Fin.elim0 j))))
  have law : Proof (n := 4) [] (.imp (WidthScan.valid (lowered (.var 2)) (.var 3))
      (WidthScan.valid (cell (.var 0) (.var 1) (.var 2)) (.var 3))) :=
    .impIntro (WidthScan.keep (.logical (.premise .zero)))
  let f := Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv ctx) law
  have q : Row Δ w g (wide (Pattern.expr v (lowered (.var 2))) (Pattern.expr v (.var 3))) := h
  rw [Carry.wideEq] at q
  have z := Links.via ctx ok f q
  exact (congrArg (Row Δ w g) (Carry.wideEq v (cell (.var 0) (.var 1) (.var 2)) (.var 3))).mpr z


def shape (a c b t : Term n) := GroupCode.operation BookCode.shape a c b t

theorem shapeEq (a c b t : Term n) :
    shape a c b t = GroupCode.operation cutCell a c (aux a c b) t := by
  let v := four a c b t
  have e := Links.onFour v (.var 0) (.var 1) (cell (.var 0) (.var 1) (.var 2)) (.var 3)
    (cutCell (.var 0) (.var 1) (.var 2) (.var 3))
  simp only [cutCell,Stock.cellTerm,tagTerm,Term.subst_binary,Pattern.substNum,Term.subst] at e
  exact e.symm

def cutReadAt (env : Proof Γ (envOk W G)) (sym : Proof Γ (symbolOk (.numeral 3) U))
    (ha : Proof Γ (expression W A)) (hc : Proof Γ (expression W C)) (hb : Proof Γ (expression W B))
    (ht : Proof Γ (expression W X)) (l : Row Γ W G (Carry.read U (aux A C B) (added A C)))
    (r : Row Γ W G (Carry.read U X (Links.denied A C))) :
    Row Γ W G (Carry.read U (shape A C B X) C) := by
  rw [shapeEq]
  exact Links.cutRead env sym ha hc (goodAux ha hc hb) ht l r

def cutWideAt {w c d t : Term n} (env : Proof Δ (envOk w g))
    (ha : Proof Δ (expression w a)) (hc : Proof Δ (expression w c))
    (hb : Proof Δ (expression w b)) (ht : Proof Δ (expression w t))
    (hd : Proof Δ (expression w d)) (fit : Row Δ w g (Links.fits a d))
    (l : Row Δ w g (wide (rawTree b) d)) (r : Row Δ w g (wide t d)) :
    Row Δ w g (wide (shape a c b t) d) := by
  rw [shapeEq]
  exact Links.cutWide env ha hc (goodAux ha hc hb) ht hd fit (widthCell env ha hc hb hd l) r

end Volumes
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
