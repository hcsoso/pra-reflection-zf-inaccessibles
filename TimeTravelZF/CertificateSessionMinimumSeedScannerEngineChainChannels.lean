import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainFixed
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

open Paired.Tape (selectZero selectSucc)
open Paired (variableAt port constant nearSite hitSite farSite savedProgram)

open SeedDescent.DepthFold (Check Contract Blueprint runSub)
open Paired.Tape (subApp)
open PathFold.Packed (Vector.Equal)
variable {r₁ r₂ : Term n} {v₀ v₁ : Fin 9 → Term n}

open SeedDescent.DepthFold.Contract (clause)

open Paired.Tape (renameVar renameBlank renameNext renameBoth)

open NumberSaved.Action (Reads retarget change project projectLink finishRead)

open Fabric.Step (data pack)
open Fabric.Step.Fold (same)
variable {P Q R : Triple n} {gt : 3 < M} {lt : 4 < M}
namespace Channels

structure Draw (Δ : List (Formula n)) (w g x : Term n) (P : Triple n) (a b : Term n) where
  valid : Triple.Valid Δ P
  head : Link Δ w g (applyAt P.head x) a
  body : Link Δ w g (applyAt P.body x) b

def Draw.cast (r : Draw Δ w g x P a b) (e : Proof Δ (same Q P))
    (ea : Proof Δ (.eq a c)) (eb : Proof Δ (.eq b f)) : Draw Δ w g x Q c f :=
  ⟨⟨SeedSymbols.move e.conjLeft r.valid.head,
     SeedSymbols.move e.conjRight.conjLeft r.valid.body,
     SeedSymbols.move e.conjRight.conjRight r.valid.tree⟩,
   Quote.cast r.head (applyMove x e.conjLeft.symmEq) ea,
   Quote.cast r.body (applyMove x e.conjRight.conjLeft.symmEq) eb⟩

def Draw.lift (r : Draw Δ w g x P a b) (e : Triple.output T s = P) : Child Δ w g x T s a b := by
  have l : T.code s.principal = P.head := congrArg Triple.head e
  have h : T.code s.subject = P.body := congrArg Triple.body e
  exact ⟨(plugEq l x).symm ▸ r.head,(plugEq h x).symm ▸ r.body⟩

def build (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < T.arity)
    (cl : Closed T) (ok : T.Good Δ) (s : DynamicSite)
    (h : s.principal = Fabric.scalar t) (bdy : s.subject = Fabric.scalar r₀)
    (p : Link Δ w g (T.expr (fun _ : Fin 1 => x) t) a)
    (q : Link Δ w g (T.expr (fun _ : Fin 1 => x) r₀) b) :
    Draw Δ w g x (Triple.output T s) a b := by
  refine ⟨Triple.Valid.out ok s,?_,?_⟩
  · simp only [Triple.output,h]
    exact Quote.chain ctx (scalar (Nat.lt_trans (by decide) lt) cl ok ctx hx t) p
  · simp only [Triple.output,bdy]
    exact Quote.chain ctx (scalar (Nat.lt_trans (by decide) lt) cl ok ctx hx r₀) q

def single (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Draw Δ w g x P a b) (j : Nat) (gt : 3 < M) :
    Draw Δ w g x (Triple.output (P.symbols M P) (Fabric.single j (model gt))) (tag j a) (tag j b) := by
  let v := h.lift (firstOut gt P P)
  exact build ctx hx lt (fun _ => rfl) (Triple.Valid.both M h.valid h.valid) _ rfl rfl
    (outTag ctx lt j v.head) (outTag ctx lt j v.body)

def join (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Draw Δ w g x P a b) (r : Draw Δ w g x Q c f) (gt : 3 < M) :
    Draw Δ w g x (Triple.output (P.symbols M Q) (Fabric.both (model gt) (second lt)))
      (tag 9 (pair a c)) (tag 9 (pair b f)) := by
  let v := h.lift (firstOut gt P Q)
  let z := r.lift (secondOut lt P Q)
  exact build ctx hx lt (fun _ => rfl) (Triple.Valid.both M h.valid r.valid) _ rfl rfl
    (outJoin ctx lt 9 v.head z.head) (outJoin ctx lt 9 v.body z.body)

def atom (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Draw Δ w g x P a b) (j : Nat) (gt : 3 < M) :
    Draw Δ w g x (Triple.output (P.symbols M P) (Fabric.atom j (model gt).principal (model gt).subject))
      (tag j a) (tag j b) := by
  let v := h.lift (firstOut gt P P)
  exact build ctx hx lt (fun _ => rfl) (Triple.Valid.both M h.valid h.valid) _ rfl rfl
    (outTag ctx lt j v.head) (outTag ctx lt j v.body)

def simple (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Draw Δ w g x P a b) (j : Nat) (gt : 3 < M) :
    Draw Δ w g x (Triple.output (P.symbols M P) (Fabric.atom j (model gt).principal (model gt).principal))
      (tag j a) (tag j a) := by
  let v := h.lift (firstOut gt P P)
  exact build ctx hx lt (fun _ => rfl) (Triple.Valid.both M h.valid h.valid) _ rfl rfl
    (outTag ctx lt j v.head) (outTag ctx lt j v.head)

def record (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (h : Draw Δ w g x P a b) (i : Link Δ w g (applyAt P.tree x) c) (gt : 3 < M) :
    Draw Δ w g x (Triple.output (P.symbols M P)
      (Fabric.record (model gt).principal (model gt).subject (model gt).proof))
      (tag 5 (pair a c)) (tag 5 (pair b c)) := by
  let v := h.lift (firstOut gt P P)
  have eq : (P.symbols M P).code (model gt).proof = P.tree := congrArg Triple.tree (firstOut gt P P)
  have t : Link Δ w g ((P.symbols M P).expr (fun _ : Fin 1 => x) (plug (model gt).proof)) c :=
    (plugEq eq x).symm ▸ i
  exact build ctx hx lt (fun _ => rfl) (Triple.Valid.both M h.valid h.valid) _ rfl rfl
    (outJoin ctx lt 5 v.head t) (outJoin ctx lt 5 v.body t)
end Channels
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
