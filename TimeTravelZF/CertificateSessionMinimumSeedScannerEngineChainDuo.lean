import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainSaved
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

variable {M : Nat}
open NumberSaved.Action (diag)
open SeedDenotation (boundVar localEq freeEq)

open TreeScan.Travel (fst snd)
open NumberSaved.Action (emit readBack total)
open ChainCode (translate)
variable {μ : Term n}

open Fabric (Triple firstOut secondOut second)
open DynamicSite (model)
variable {p₀ q₀ a₀ b₀ c₀ f₀ y₀ z₀ : Term n}

structure Duo (Δ : List (Formula n)) (w g x p a b : Term n) where
  valid : Triple.Valid Δ (Paired.data p)
  head : Link Δ w g (applyAt (fst p) x) a
  body : Link Δ w g (applyAt (snd p) x) b

def Duo.cast (h : Duo Δ w g x p₀ a b) (ep : Proof Δ (.eq p₀ q₀))
    (ea : Proof Δ (.eq a y)) (eb : Proof Δ (.eq b z)) : Duo Δ w g x q₀ y z := by
  have l := mapOne .leftCode ep
  have r := mapOne .rightCode ep
  have s := SeedSymbols.move l.symmEq h.valid.head
  exact ⟨⟨s,SeedSymbols.move r.symmEq h.valid.body,s⟩,
    Quote.cast h.head (applyMove _ l) ea,Quote.cast h.body (applyMove _ r) eb⟩

def Duo.out (ok : T.Good Δ) (s : DynamicSite)
    (left : Link Δ w g (applyAt (T.code s.principal) x) a)
    (right : Link Δ w g (applyAt (T.code s.subject) x) b) :
    Duo Δ w g x (Paired.output T s) a b := by
  have l := pairFields.left (Γ := Δ) (T.code s.principal) (T.code s.subject)
  have r := pairFields.right (Γ := Δ) (T.code s.principal) (T.code s.subject)
  have sym := SeedSymbols.move l (Slot.valid ok _)
  exact ⟨⟨sym,SeedSymbols.move r (Slot.valid ok _),sym⟩,
    Quote.cast left (applyMove _ l.symmEq) (.refl _),Quote.cast right (applyMove _ r.symmEq) (.refl _)⟩

def produce (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (lt : 4 < T.arity) (cl : Closed T) (ok : T.Good Δ)
    (h : Link Δ w g (T.expr (fun _ : Fin 1 => x) t) a)
    (l : Link Δ w g (T.expr (fun _ : Fin 1 => x) r₀) b) :
    Duo Δ w g x (Paired.output T (Paired.node t r₀)) a b :=
  Duo.out ok _ (Quote.chain ctx (scalar (Nat.lt_trans (by decide) lt) cl ok ctx hx t) h)
    (Quote.chain ctx (scalar (Nat.lt_trans (by decide) lt) cl ok ctx hx r₀) l)

structure Child (Δ : List (Formula n)) (w g x : Term n) (T : Slot n) (s : DynamicSite) (a b : Term n) where
  head : Link Δ w g (T.expr (fun _ : Fin 1 => x) (s.headAt (.var 0))) a
  body : Link Δ w g (T.expr (fun _ : Fin 1 => x) (s.body (.var 0))) b

def Child.ofOutput (h : Duo Δ w g x p₀ a b) (e : Triple.output T s = Paired.data p₀) :
    Child Δ w g x T s a b := by
  have l : T.code s.principal = fst p₀ := congrArg Triple.head e
  have r : T.code s.subject = snd p₀ := congrArg Triple.body e
  exact ⟨(plugEq l x).symm ▸ h.head,(plugEq r x).symm ▸ h.body⟩

def slot (M : Nat) (p q : Term n) := (Paired.data p).symbols M (Paired.data q)

def incOut (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Duo Δ w g x p₀ a b) (j : Nat) :
    Duo Δ w g x (Paired.output (slot M p₀ p₀)
      (Paired.node (tagTerm j ((model (Nat.lt_trans (by decide : 3 < 4) lt)).headAt (.var 0)))
        (tagTerm j ((model (Nat.lt_trans (by decide : 3 < 4) lt)).body (.var 0))))) (tag j a) (tag j b) := by
  let gt := Nat.lt_trans (by decide : 3 < 4) lt
  let l := Child.ofOutput h (firstOut gt _ (Paired.data p₀))
  have ok := Triple.Valid.both M h.valid h.valid
  exact produce ctx hx lt (fun _ => rfl) ok (outTag ctx lt j l.head) (outTag ctx lt j l.body)

def joinOut (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Duo Δ w g x p₀ a b) (r : Duo Δ w g x q₀ c f) (j : Nat) :
    Duo Δ w g x (Paired.output (slot M p₀ q₀)
      (Paired.node (joinCode j ((model (Nat.lt_trans (by decide : 3 < 4) lt)).headAt (.var 0))
        ((second lt).headAt (.var 0))) (joinCode j ((model (Nat.lt_trans (by decide : 3 < 4) lt)).body (.var 0))
        ((second lt).body (.var 0))))) (tag j (pair a c)) (tag j (pair b f)) := by
  let gt := Nat.lt_trans (by decide : 3 < 4) lt
  let i := Child.ofOutput h (firstOut gt _ (Paired.data q₀))
  let o := Child.ofOutput r (secondOut lt (Paired.data p₀) _)
  have ok := Triple.Valid.both M h.valid r.valid
  exact produce ctx hx lt (fun _ => rfl) ok (outJoin ctx lt j i.head o.head)
    (outJoin ctx lt j i.body o.body)

open Library.Partial (key)
def zeros (r d : Term n) :
    Proof Δ (.eq (translated r d (cons .one .zero)) (tag 1 (.numeral Base.Equations.literal))) :=
  (mapTwo Substitution.raise (.refl _) (SeedDenotation.zeroEq d)).eqTrans
    ((raiseTag r 1 _).eqTrans (binMove .nodeCode (.refl _) (lit r)))

def increments (r d a : Term n) :
    Proof Δ (.eq (translated r d (cons (.numeral 2) a)) (tag 2 (translated r d a))) :=
  (mapTwo Substitution.raise (.refl _) (SeedDenotation.succEq a d)).eqTrans (raiseTag r 2 _)

def binaries (mul : Bool) (r d a b : Term n) :
    Proof Δ (.eq (translated r d (split (.numeral (key mul)) a b))
      (tag (key mul) (pair (translated r d a) (translated r d b)))) := by
  have h : Proof Δ (.eq (SeedDenotation.arithmetic (split (.numeral (key mul)) a b) d)
      (tag (key mul) (pair (SeedDenotation.arithmetic a d) (SeedDenotation.arithmetic b d)))) := by
    cases mul
    · exact SeedDenotation.addEq _ _ _
    · exact SeedDenotation.mulEq _ _ _
  exact (mapTwo Substitution.raise (.refl _) h).eqTrans
    ((raiseTag r _ _).eqTrans (binMove .nodeCode (.refl _) (raisePair r _ _)))

def Values (Δ : List (Formula n)) (w g x p l d a : Term n) :=
  Duo Δ w g x p (translated (.unary .succ l) (.unary .succ d) a) (translated l d a)

def empty (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M) (l d : Term n) :
    Values Δ w g x (Paired.blank M) l d (cons .one .zero) := by
  let S := Paired.port M (Paired.constant n) (.zero : Term n)
  have ok : S.Good Δ := fun _ => fixedSymbol (.zero 3)
  have q : Link Δ w g (S.expr (fun _ : Fin 1 => x) .zero) (.numeral Base.Equations.literal) :=
    by
      have z := numCode (T := S) (ρ := fun _ : Fin 1 => x) (Δ := Δ) lt 0
      rw [Target.startNat] at z
      exact Quote.cast (Quote.same ctx (literalOk _)) z.symmEq (.refl _)
  let r := outTag ctx lt 1 q
  exact (produce ctx hx lt (fun _ => rfl) ok r r).cast (.refl _) (zeros _ _).symmEq (zeros _ _).symmEq

def nextValue (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Values Δ w g x p₀ l d a) :
    Values Δ w g x (Paired.next (Nat.lt_trans (by decide : 3 < 4) lt) p₀) l d (cons (.numeral 2) a) :=
  (incOut ctx hx lt h 2).cast (.refl _) (increments _ _ _).symmEq (increments _ _ _).symmEq

def twoValues (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Values Δ w g x p₀ l d a) (r : Values Δ w g x q₀ l d b) (mul : Bool) :
    Values Δ w g x (Paired.both lt mul p₀ q₀) l d (split (.numeral (key mul)) a b) :=
  (joinOut ctx hx lt h r (key mul)).cast (.refl _) (binaries _ _ _ _ _).symmEq (binaries _ _ _ _ _).symmEq
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
