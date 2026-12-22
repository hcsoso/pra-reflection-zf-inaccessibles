import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineChainTermProof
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
namespace Fixed
open AnswerCode.Route.Service (numeralStep)
variable {v₂ : Fin 4 → Term n}

def zeroAt (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) :
    NumberSaved.Action.Reads Δ w g x (target .zero) (target .zero) := by
  have l := NumberSaved.Action.act ctx hx (m := 0) (s := Fin.elim0) (v := Fin.elim0)
    (fun i => Fin.elim0 i) .zero
  exact retarget (change l Quote.quoteZero) Quote.quoteZero.symmEq

def next (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (r : NumberSaved.Action.Reads Δ w g x (target a) (target a)) :
    NumberSaved.Action.Reads Δ w g x (target (.unary .succ a)) (target (.unary .succ a)) := by
  have l := NumberSaved.Action.unary ctx hx .succ r.small
  let k := Quote.chain ctx l (unaryLink ctx .succ r.link)
  exact retarget (change ⟨appOne .succ r.small,k⟩ (numeralStep _)) (numeralStep _).symmEq

def goal (v : Fin 4 → Term n) (i p : Term n) :=
  Formula.conj (envOk (v 1) (v 2)) (.conj (expression (v 1) (v 3))
    (Report.link (v 1) (v 2) (NumberSaved.Action.call (v 3) (target i)) (target i) p))

def iterator : RowIteration 3 where
  claim := goal
  free _ _ _ := .conj (.eq _ _) (.conj (.eq _ _) (Report.linkPlain ..))
  sub := by
    intro n l v i c σ
    simp only [goal,envOk,expression,Report.subLink,NumberSaved.Action.call,appCode,
      CompileTerm.Checked.out,SourceProgram.Checked.AllowanceRead.target,cons,Formula.subst,
      Term.subst_binary,Term.subst_one,Term.subst_zero,Term.subst_unary]
  move := by
    intro n Γ v i a b e h
    exact .conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft (Report.linkMove e h.conjRight.conjRight))

def step : iterator.Step := by
  have h : Proof [iterator.input] iterator.input := .logical (.premise .zero)
  let a := h.conjRight
  let r := next a.conjLeft a.conjRight.conjLeft (a := .var 0)
    ⟨numeralOk _ _,Report.get a.conjRight.conjRight⟩
  exact ⟨_,.conjIntro a.conjLeft (.conjIntro a.conjRight.conjLeft (Report.put r.link))⟩

def read (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (i : Term n) :
    NumberSaved.Action.Reads Δ w g x (target i) (target i) := by
  let v := SeedDescent.DepthFold.four i w g x
  let l := zeroAt ctx hx
  have base : Proof Δ (iterator.claim v .zero l.link.row.code) :=
    .conjIntro ctx (.conjIntro hx (Report.put l.link))
  exact ⟨numeralOk _ _,Report.get (iterator.finish step base).conjRight.conjRight⟩

def pairRead (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (a b : Term n) :
    NumberSaved.Action.Reads Δ w g x (pair (target a) (target b)) (pair (target a) (target b)) := by
  let l := read ctx hx a
  let r := read ctx hx b
  exact ⟨appTwo .pairCode l.small r.small,
    Quote.chain ctx (NumberSaved.Action.binary ctx hx .pairCode l.small r.small)
      (binaryLink ctx .pairCode l.link r.link)⟩

def emitted (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (a : Term n) :
    Link Δ w g (applyAt (emit (target a)) x) (target a) :=
  finishRead ctx hx (read ctx (projectLink ctx hx).left a)

def emittedPair (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (a b : Term n) :
    Link Δ w g (applyAt (emit (pair (target a) (target b))) x) (pair (target a) (target b)) :=
  finishRead ctx hx (pairRead ctx (projectLink ctx hx).left a b)

def combine (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x)) (lt : 4 < M)
    (ha : Proof Δ (symbolOk (.numeral 3) a)) (hb : Proof Δ (symbolOk (.numeral 3) b))
    (p : Link Δ w g (applyAt a x) c) (q : Link Δ w g (applyAt b x) f) :
    Link Δ w g (applyAt (Leaf.combine (Nat.lt_trans (by decide : 3 < 4) lt) a b) x) (pair c f) := by
  let S := Triple.symbols ⟨a,b,a⟩ M ⟨a,a,a⟩
  have ok : S.Good Δ := Triple.Valid.both M ⟨ha,hb,ha⟩ ⟨ha,ha,ha⟩
  let gt := Nat.lt_trans (by decide : 3 < 4) lt
  let u := model gt
  let ρ := fun _ : Fin 1 => x
  have l : Link Δ w g (S.expr ρ (u.headAt (.var 0))) c :=
    (plugEq (T := S) (f := u.principal) S.replaceMarker x).symm ▸ p
  have r : Link Δ w g (S.expr ρ (u.body (.var 0))) f :=
    (plugEq (T := S) (f := u.subject) (S.replaceAuxiliary ⟨0,by change 0 < M;omega⟩) x).symm ▸ q
  let h := scalar (T := S) gt (fun _ => rfl) ok ctx hx
    (Travel.pair (u.headAt (.var 0)) (u.body (.var 0)))
  exact Quote.chain ctx h (Quote.cast (binaryLink ctx .pairCode l r)
    (binaryCode (T := S) (ρ := ρ) (t := u.headAt (.var 0)) (r₀ := u.body (.var 0))
      .pairCode (Nat.lt_trans (by decide) lt)).symmEq (.refl _))
end Fixed
end Eval
end Numerics
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
