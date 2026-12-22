import TimeTravelZF.CertificateSessionMinimumSeedScannerCutProof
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
set_option maxHeartbeats 160000

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open TreeScan (provesAt cutCell push deniedCtx cutRule)
open Script.Scan (nonzeroTerm liveEq)
open ScanTable
open Template (Row)
open Dynamic.Session.UnaryRead (evaluate)
namespace Cut
variable {S : Slot 2} {q : Program 3} {a b g l t x : Term n}

open ScannerCode (fixedP)
open Transfer Aux Aux.Replay
open RootCut (four)
open Safe (hit)
variable {Γ : List (Formula 2)} {W G A B C D X Y : Term 2}
def unitCode : Term 2 := Pattern.expr (fun j : Fin 0 => Fin.elim0 j) (.one (n := 0))

def left (ctx : Proof Γ (envOk W G))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B)) (hc : Proof Γ (expression W C))
    (hx : Proof Γ (symbolOk (.numeral 3) X)) (hy : Proof Γ (symbolOk (.numeral 3) Y))
    (p : Row Γ W G (hit X A B C)) :
    Safe.Accepted Γ W G A B C (PathCode.either 3 X Y) :=
  ⟨SeedSymbols.either hx hy, Safe.eitherAt false ctx hx hy ha hb hc p⟩

def bodyReader (ctx : Proof Γ (envOk W G))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B)) (hc : Proof Γ (expression W C))
    (hx : Proof Γ (symbolOk (.numeral 3) X))
    (p : Row Γ W G (hit (fixedP cutRule) A B C)) :
    Safe.Accepted Γ W G A B C (ScannerCode.literals (ScannerCode.basics X)) := by
  let y := PathCode.either 3 (fixedP TreeScan.clashRule) (ScannerCode.basics X)
  have tail : Proof Γ (symbolOk (.numeral 3) y) :=
    SeedSymbols.either (fixedSymbol TreeScan.clashRule) (SeedSymbols.basics hx)
  let node := left ctx ha hb hc (fixedSymbol cutRule) tail p
  let branch := Safe.wrap ctx ha hb hc TreeScan.splitRule node
  exact Safe.wrap ctx ha hb hc (Literal.rule Literal.successorBody)
      (Safe.wrap ctx ha hb hc TreeScan.Inst.rule branch)

def hitReader (ctx : Proof Γ (envOk W G))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B)) (hc : Proof Γ (expression W C))
    (hx : Proof Γ (symbolOk (.numeral 3) X))
    (p : Row Γ W G (hit (fixedP cutRule) A B C)) :
    Row Γ W G (hit (ScannerCode.scanner X) A B C) :=
  (Safe.books ctx ha hb hc transferBooks (bodyReader ctx ha hb hc hx p)).yes

def arrowReader (ctx : Proof Γ (envOk W G))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B)) (hc : Proof Γ (expression W C))
    (hx : Proof Γ (symbolOk (.numeral 3) X)) :
    Row Γ W G (arrow (hit (fixedP cutRule) A B C) (hit (ScannerCode.scanner X) A B C)) := by
  have l := Safe.hitOk (x := fixedP cutRule) (fixedSymbol cutRule) ha hb hc
  have r := Safe.hitOk (SeedSymbols.scanner hx) ha hb hc
  have h := hitReader (extendEnv l ctx) ha hb hc hx ⟨_,premise ctx l⟩
  exact ⟨_,introArithmetic ctx l r h.check⟩

def slot (x : Term 2) : Slot 2 := ⟨capacity.width,fun _ => x,fun _ => .zero⟩
def marker := Slot.marker capacity.width
theorem room (x : Term 2) : Fits (slot x) := capacity.fits _ (Nat.le_refl _)
def compiled (x : Term 2) : (slot x).compiled Γ x marker := by
  unfold Slot.compiled marker
  rw [show capacity.width = (slot x).arity from rfl,Slot.replaceMarker]
  exact .refl _

def checkValid (ok : S.Good Γ) (r : Fits S) (hx : S.compiled Γ X q) :
    Proof Γ (symbolOk (.numeral 2) (Bridge.checkWord X)) :=
  SeedSymbols.move (Bridge.checkCode r.gate hx) (Slot.valid ok (TreeScan.checkAt q))

def validRead (hx : Proof Γ (symbolOk (.numeral 3) X))
    (ha : Proof Γ (expression W A)) (hb : Proof Γ (expression W B)) :
    Proof Γ (well W (reads X A B)) := by
  have ok : (slot X).Good Γ := fun _ => hx
  have v := checkValid ok (room X) (compiled X)
  exact equalsOk (applicationOk v (consArgs ha (consArgs hb (nilArgs _))))
    (Pattern.exprProof _ (fun j => Fin.elim0 j) .one)
end Cut
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
