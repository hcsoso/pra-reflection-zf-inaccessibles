import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainRaised
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeftFire
import TimeTravelZF.CertificateSessionMinimumSeedNumberSavedRead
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
namespace Eval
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



variable {w c e f τ l : Term n}

open PathFold.Packed
open Quote (Link)
variable {T : Slot n}

open ClaimCode.Path (raised raiseApp raiseRef vectorCons vectorNil appMove)
open NumberSaved.Action (bin uni raiseBin)
open SeedDenotation (tag arithmetic pair)
open SourceProgram.Checked.AllowanceRead (target)
open Fabric.Agree
open Translation (split)
variable {o j₀ k₀ : Term n}
attribute [local irreducible] Arithmetic.Certificate.program

open Template (pairMove)
open SourceProgram.Checked (AllowanceRead.call)
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger
variable {m₀ : Nat} {t r₀ : Term 1} {ρ : Fin 1 → Term n}


def unaryLink (ctx : Proof Δ (envOk w g)) (f : Program 1) (h : Link Δ w g a b) :
    Link Δ w g (uni f a) (uni f b) :=
  Quote.replaceAll ctx f (xs := fun _ : Fin 1 => a) (ys := fun _ : Fin 1 => b) (fun _ => h)

def binaryLink (ctx : Proof Δ (envOk w g)) (f : Program 2) (h : Link Δ w g a b)
    (l : Link Δ w g x y) : Link Δ w g (bin f a x) (bin f b y) :=
  Quote.replaceAll ctx f (xs := Scan.slots a x) (ys := Scan.slots b y)
    (Fin.cases h (Fin.cases l (fun i => Fin.elim0 i)))

def unaryCode (f : Program 1) (h : Slot.peak f < T.arity) :
    Proof Δ (.eq (T.expr ρ (.unary f t)) (uni f (T.expr ρ t))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (T.unaffected f h).symmEq (.refl _)))

def binaryCode (f : Program 2) (h : Slot.peak f < T.arity) :
    Proof Δ (.eq (T.expr ρ (.binary f t r₀)) (bin f (T.expr ρ t) (T.expr ρ r₀))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (T.unaffected f h).symmEq (.refl _)))

theorem peakNum (i : Nat) : Slot.termPeak (.numeral (n := 1) i) = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change max 0 (max (Slot.termPeak (.numeral (n := 1) i)) 0) = 0
    rw [ih]
    rfl

def numCode (gt : 4 < T.arity) (j : Nat) :
    Proof Δ (.eq (T.expr ρ (.numeral j)) (.numeral (Target.N j))) := by
  have e := (T.staticTerm (Δ := Δ) ρ (.numeral j) (by rw [peakNum]; omega)).symmEq
  rw [NumericOnly.numeralAt] at e
  exact e.eqTrans (SeedDenotation.numeralEq j).symmEq

def tagCode (gt : 4 < T.arity) (j : Nat) :
    Proof Δ (.eq (T.expr ρ (tagTerm j t)) (tag j (T.expr ρ t))) :=
  (binaryCode .nodeCode (Nat.lt_trans (by decide) gt)).eqTrans
    (binMove .nodeCode (numCode gt j) (.refl _))

def tagLink (ctx : Proof Δ (envOk w g)) (j : Nat) (h : Link Δ w g x y) :
    Link Δ w g (tag j x) (tag j y) :=
  binaryLink ctx .nodeCode
    (Quote.same ctx (moveExpr (SeedDenotation.numeralEq _)
      (Pattern.exprProof _ (fun i => Fin.elim0 i) _))) h

def outTag (ctx : Proof Δ (envOk w g)) (gt : 4 < T.arity) (j : Nat)
    (h : Link Δ w g (T.expr ρ t) x) : Link Δ w g (T.expr ρ (tagTerm j t)) (tag j x) :=
  Quote.cast (tagLink ctx j h) (tagCode gt j).symmEq (.refl _)

def outJoin (ctx : Proof Δ (envOk w g)) (gt : 4 < T.arity) (j : Nat)
    (h : Link Δ w g (T.expr ρ t) x) (k : Link Δ w g (T.expr ρ r₀) y) :
    Link Δ w g (T.expr ρ (joinCode j t r₀)) (tag j (pair x y)) :=
  outTag ctx gt j (Quote.cast (binaryLink ctx .pairCode h k)
    (binaryCode .pairCode (Nat.lt_trans (by decide) gt)).symmEq (.refl _))

def outLiteral (ctx : Proof Δ (envOk w g)) (gt : 4 < T.arity)
    (h : Link Δ w g (T.expr ρ t) x) :
    Link Δ w g (T.expr ρ (Literal.numeral t)) (uni Literal.program x) :=
  Quote.cast (unaryLink ctx Literal.program h)
    (unaryCode _ (Nat.lt_trans (by decide) gt)).symmEq (.refl _)

def literalAt (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (D : Nat) (j : Term n) :
    Link Δ w g ((Paired.port D (Paired.constant n) j).expr (fun _ : Fin 1 => x) (Paired.markerAt D (.var 0)))
      (target j) := by
  let S := Paired.port D (Paired.constant n) j
  have ok : S.Good Δ := fun _ => fixedSymbol (.zero 3)
  have e : S.code (Slot.unaryMark (.zero D)) = RootCode.gate (.unary Fuel.numbers j) :=
    S.markCode (.zero D)
  have eq : Proof Δ (.eq (S.code (Slot.unaryMark (.zero D))) (.unary Fuel.numbers j)) := by
    rw [e]
    exact RootCode.yes _ _ (Fuel.numbersOk j)
  exact ⟨S.exprOk ok (fun _ : Fin 1 => x) (fun _ => hx) (Paired.markerAt D (.var 0)),numeralOk _ _,
    (SourceProgram.Checked.AllowanceRead.correctRow ctx hx j).cast
      (pairMove 1 (SourceProgram.Checked.AllowanceRead.move eq.symmEq x) (.refl _))⟩

end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
