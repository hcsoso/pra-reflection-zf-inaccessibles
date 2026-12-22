import TimeTravelZF.CertificateSessionMinimumContextLeastFundedPrice
import TimeTravelZF.CertificateSessionPriceFloorPaid
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 1600000

namespace Session
variable {D : Session}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (tickets updatesAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service renaming emitAt → runAt, update → replyAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming tagged → taggedWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch renaming switchAt → selectTag
namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofTicket)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode renaming branch → queueBranch
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open History History.Generate History.Generate.Command
open Script.Scan TreeScan.Travel.Grid TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree Stopping
open Inputs Inputs.Archive Inputs.Archive.Links
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected
variable {i g b l r sz : Term n} {selector rest back : Program 3}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Block (roofEq)
open TagChoice (pairOrder)
variable {tags : List Nat}

variable {f reply minF minR : Program 3}
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register renaming pack → returnWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed renaming rows → seedRows
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair
open Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy (padLabels)
variable {k : Nat} {p : Program 2} {leaf : Program 3}

open Lowering Travel.Agreement.ProofTree.Depth
open TreeScan.Library.Encode (val)
open Source.Quote (num form)
open Deduction Deduction.Permanent Deduction.Permanent.Merge
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf
open Arithmetic.Certificate.Parameter.Slot (packedCost)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Unary.Child renaming law → childLaw, facts → childFacts, applyAt → childAt
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Branch renaming pack → registerWord
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay renaming pack → replayWord
variable {Θ : Aux.Ctx} {A : Aux.F} {y x pc log labels tape w shelf ctx xs cs : Term n}

open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Blocked (Entry)
variable {sites : List (Aux.F × Aux.Num)} {M : Model} {init : Program 1}

open ScanTable.FixedLookup


namespace FirstIssues
open Numeric
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open Service.Least.Drawing
open Service.Least.Drawing.Route

open Transfer
open Launch.BankSeed.Numerals.Batch.Mixed (requestRoofs)
variable {op : LeastLeaf.Op} {o m : Nat}

open Launch.BankSeed.Numerals Launch.BankSeed.Numerals.Batch Launch.BankSeed.Numerals.Batch.Supply
open Service.Least
open Cross.Vault.Outer.SetBirth.Loaded.Permit
namespace LeastStep
variable {op : LeastLeaf.Op} {o m : Nat}

open Schedule
open Collect.Shared (Output)
open Initial.Journal (bookAt tokens proofsAt)
open Ledger
variable {l₀ : List Lookup.Entry}


open Schedule.Transfer.Dest renaming sites → oldSites
open Ledger.Minimum (savedFrame question)
open Physical.Opening.Birth.OrdinaryCall (reference)
open Initial.Journal
open Inaccessible.Induction.Provenance.Frozen (original guardedBy)
variable {N r : Term n}



namespace SiteCredit
open Inaccessible.Induction.Provenance (prior)
open Travel.Funding (required)
open Arithmetic.Certificate
open Cert.Vault.Special.Mixed (selectZero selectLive)
variable {q p : Program 1} {z : Term n}


open SourceProgram.Checked.AllowanceRead (allowanceRow)
open SourceProgram.Checked.AllowanceRead renaming call → quoted
open SourceProgram.Checked.NumeralOrder (bound boundOk)
open Admission.Verify (callOk)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open ClaimCode.Matching (headArgs)
open Assembly (envOk expression equals arrowOk)
open Template (Row pairMove)
variable {Ξ : List (Formula 2)} {g₀ w₀ i₀ j₀ x₀ y₀ : Term 2}

open Assembly (numeralOk equalsOk applyRow)
open SourceProgram.Checked.AllowanceRead (target)
open AnswerCode.Route.Enumeration (reserveAt)

open TimeTravelZF.ReflectionEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming combined → legacyGate
open Pattern (Slots)
open Uniform.Fields (ScreenRoom)
open Mode.Screen (catalogTest numericalTest)

def schema (g f : Program 1) := consequence g f (.var (n := 3) 0) (.var 1) (.var 2)
def costAt : Term 3 := required (sourceF (.var 1))
def badAt : Formula 3 :=
  (Internal.lower (Travel.credit (Annotation.pivot (.var 0))) costAt).neg
def indexAt : Term 3 := Links.target (.var 0) (.var 1)

def renderedWord (σ : Slots 2 3) (g f : Term 2) :=
  Arithmetic.Certificate.Scan.arrow (equals (quoted g (Pattern.expr (σ 0) indexAt)) (Pattern.expr (σ 0) .one))
    (Arithmetic.Certificate.Scan.arrow (Pattern.form σ badAt) (bound (quoted f (σ 0 2)) (Pattern.expr (σ 0) costAt)))

structure Space (k : Nat) (S : Slot 2) : Prop where
  paid : Slot.formulaPeak (paidLaw (.var (n := 2) 0) (.var 1)) < S.arity
  index : Slot.termPeak indexAt < S.arity
  cost : Slot.termPeak costAt < S.arity
  bad : Slot.formulaPeak badAt < S.arity
  gate : Slot.MinimumGate.Room k S
  screen : ScreenRoom k S
  accept : Admission.Verify.Room S

def render {g f : Program 1} (space : Space k slot) (σ : Slots 2 3)
    (h : slot.compiled Ξ g₀ g) (l : slot.compiled Ξ w₀ f) :
    Proof Ξ (.eq (renderedWord σ g₀ w₀) (slot.form σ (schema g f))) := by
  let gt := space.screen.wide
  have idx := slot.staticTerm (Δ := Ξ) (σ 0) indexAt space.index
  have u : Proof Ξ (.eq (quoted g₀ (Pattern.expr (σ 0) indexAt))
      (slot.expr (σ 0) (.unary g indexAt))) :=
    mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (mapTwo .nodeCode h (mapTwo .nodeCode idx (.refl _))))
  have yes := Template.pairMove 1 u (slot.staticTerm (σ 0) .one (Nat.lt_of_lt_of_le (by decide) gt))
  have r := Admission.Verify.appMove l (σ 0 2)
  have s := slot.staticTerm (Δ := Ξ) (σ 0) costAt space.cost
  have eq := binMove (slot := slot) (σ := σ 0) (x := .unary f (.var 2)) gt .sub (by decide) r s
  exact Template.pairMove 3 yes (Template.pairMove 3 (slot.staticForm σ badAt space.bad)
    (Template.pairMove 1 (binMove (slot := slot) (σ := σ 0) gt .add (by decide) s eq) r))

def auxiliary (S : Slot 2) (x y u : Term 2) (k : Nat) : Slot 2 :=
  { S with unarySymbols := fun
    | 0 => .binary (Fuel.price k) x y
    | 1 => .binary Fuel.allowance x y
    | _ => u }

def passGuard {f : Program 1} (ok : slot.Good Ξ) (h : slot.compiled Ξ x₀ f) :
    slot.compiled Ξ (RootCode.gate x₀) f := by
  have good : Proof Ξ (Assembly.symbolOk .one x₀) :=
    (mapTwo Symbol.valid h (.refl .one)).eqTrans (Slot.valid ok f)
  exact (RootCode.yes _ _ good).eqTrans h

def rawCode (k : Nat) (u : Term 2) :=
  GateCode.select 1 (ScannerCode.fixedP catalogTest)
    (RootCode.gate (GateCode.wrap k (RootCode.gate u)))
    (ScannerCode.fixedP (legacyGate Mode.baseline k))

def gateWord (k : Nat) (x y u : Term 2) :=
  GateCode.select 1 (ScannerCode.fixedP numericalTest)
    (RootCode.gate (Admission.Verify.gateAt (RootCode.gate (rawCode k u)) (.binary Fuel.allowance x y)))
    (rawCode k u)

def compileGate (space : Space k slot) (ok : slot.Good Ξ)
    (inner : slot.compiled Ξ (RootCode.gate g₀) q)
    (allow : slot.compiled Ξ (.binary Fuel.allowance x₀ y₀) p) :
    slot.compiled Ξ (gateWord k x₀ y₀ g₀) (checked k q p) := by
  let gt := space.screen.wide
  have rawEq := Slot.MinimumGate.guarded space.gate ok inner
  have e : slot.compiled Ξ (rawCode k g₀) (Mode.Screen.ordinary k (raw k q)) :=
    Admission.Verify.chooseCode gt (Slot.compiled.fixed _ space.screen.catalog) rawEq
      (Slot.compiled.fixed _ space.screen.fallback)
  have adm := Admission.Verify.acceptCode space.accept allow (passGuard ok e)
  exact Admission.Verify.chooseCode gt (Slot.compiled.fixed _ space.screen.numerical)
    (passGuard ok adm) e

def spaceCapacity (k : Nat) : Capacity (Space k) := by derive_capacity

structure Wire (S : Slot 2) (D : Session) extends PriceFloor.Channel S D where
  u : Term 2
  gate : ∀ {Ξ}, S.Good Ξ → S.compiled Ξ (gateWord D.k x y u) D.site

def execute (ch : Wire slot D) (room : SeedRoom D.k slot)
    (fit : (spaceCapacity D.k).width ≤ slot.arity) :
    Procedure slot Δ (schema D.site D.fuel |>.subst (triple t r i)) where
  run {Ξ w σ} ok v G := by
    let S := auxiliary slot ch.x ch.y ch.u D.k
    let gt := room.wide
    let f := Slot.unaryMark (.zero S.arity)
    let p := Slot.unaryMark (.proj (⟨0,Nat.lt_trans (by decide) gt⟩ : Fin S.arity))
    let q := Slot.unaryMark (.proj (⟨1,Nat.lt_trans (by decide) gt⟩ : Fin S.arity))
    have hf {Γ} : S.compiled Γ (.binary (Fuel.price D.k) ch.x ch.y) f := by
      unfold Slot.compiled f
      rw [Slot.markCode (slot := S)]
      exact (RootCode.yes _ _ (Fuel.priceOk _ _ _)).symmEq
    have hp {Γ} : S.compiled Γ (.binary Fuel.allowance ch.x ch.y) p := by
      unfold Slot.compiled p
      rw [Slot.markCode (slot := S)]
      exact (RootCode.yes _ _ (Fuel.allowanceOk _ _)).symmEq
    have hq : S.compiled Ξ (RootCode.gate ch.u) q := by
      unfold Slot.compiled q
      rw [Slot.markCode (slot := S)]
      exact .refl _
    have room' : SeedRoom D.k S :=
      ⟨⟨gt,room.seed,room.move⟩,room.fields,room.selector⟩
    let τ := slot.plug σ (triple t r i)
    let cap := (spaceCapacity D.k).fits S fit
    let prog : Procedure S [] (schema (checked D.k q p) f) :=
      conclude room' cap.paid hf hp q (.var 0) (.var 1) (.var 2)
    let out := prog.run ok (slot.plugOk ok v (triple t r i)) (slot.stack ok v G Δ)
    let start := render cap τ (compileGate cap ok hq hp) hf
    let finish := render ((spaceCapacity D.k).fits slot fit) τ (ch.gate ok) ch.toChannel.compiled
    have res : Template.Row Ξ w ((slot.stack ok v G Δ).tail 0)
        (slot.form τ (schema D.site D.fuel)) := out.cast (start.symmEq.eqTrans finish)
    unfold τ at res
    rw [slot.stackEq,slot.plugForm] at res
    exact res

def finishLaw (y z : Term n) := Formula.imp (Internal.lower y z) (Internal.lower (Launch.limit y) z)
def finishProof (y z : Term n) : Proof [] (finishLaw y z) :=
  .impIntro (withinNext (withinNext (withinNext (.logical (.premise .zero)))))

def charges (ch : Wire slot D) (room : SeedRoom D.k slot)
    (fit : (spaceCapacity D.k).width ≤ slot.arity) : Charges slot D := by
  intro n Γ a t r N old hz eq
  let gt := room.wide
  let c := Term.unary (packedCost D.fuel) a
  let x := Travel.credit (Annotation.pivot t)
  let z := required (sourceF r)
  have law := execute (Δ := Γ) (t := t) (r := r) (i := fst a) ch room fit
  simp only [Formula.neg,schema,consequence,conclusion,Internal.lower,Travel.credit,Annotation.pivot,
    Funding.required,sourceF,Links.target,Links.record,Links.fixedPart,Links.site,Ledger.entry,
    Links.number,Annotation.origin,Annotation.counter,Annotation.left,Annotation.frame,Annotation.page,
    Links.context,Annotation.deps,Links.notes,children,fst,snd,Travel.pair,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst] at law
  have due := law.impElim (expose room old hz)
  have h : Procedure slot Γ (.imp (Internal.lower x z).neg (Internal.lower c z)) := by
    refine .impElim (.impIntro (.impIntro ?_)) due
    exact .bound gt (.symm gt (.small gt (.unaryApp D.fuel (.refl (.app .leftCode (Fin.cases a Fin.elim0))))))
      (.small gt (.refl _)) (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
  have pos : Procedure slot Γ (.imp (Internal.lower x z) (Internal.lower N z)) := by
    refine .impElim (.impIntro (.impIntro ?_)) eq
    exact .bound gt (.logical (.premise (.succ .zero))) (.small gt (.refl z))
      (.logical (.premise .zero))
  refine Service.byCases gt pos ?_
  refine .impElim (.impIntro (.impIntro ?_)) h
  let Ω := (Internal.lower x z).neg :: (Formula.imp (Internal.lower x z).neg (Internal.lower c z)) :: Γ
  have l := Procedure.fixed (slot := slot) (Γ := Ω) (Fin.cases c (Fin.cases z Fin.elim0))
    (finishProof (.var 0) (.var 1)) (Nat.lt_of_lt_of_le (by decide) gt)
  simp only [finishLaw,Internal.lower,Launch.limit,Launch.amount,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst] at l
  exact .bound gt (.symm gt (PriceFloor.readBudget gt D.k c a)) (.small gt (.refl z))
    (l.impElim (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

open Uniform.Fields (frameWidth)
def screened (b : Uniform.Fields) (P : Slot.Ports) (k : Nat)
    (rest back : Program 3) (cmd : Program 2) (u : Term 2)
    (rawEq : P.unary 0 = GateCode.wrap k (RootCode.gate u))
    (testEq : b.test = Uniform.Fields.ordinaryCode k P)
    (space : ScreenRoom k (b.frame k P)) :
    Wire (b.frame k P) (b.screenedService k P rest back cmd) := by
  refine ⟨PriceFloor.screened b k P rest back cmd,u,?_⟩
  intro Ξ _
  let S := b.frame k P
  have r : S.compiled Ξ (RootCode.gate (P.unary 0)) (b.rawAt k P) := by
    unfold Slot.compiled S
    rw [Uniform.Fields.rawAtCode]
    exact .refl _
  have a : S.compiled Ξ (RootCode.gate b.admission) (b.siteAtFrame k P) := by
    unfold Slot.compiled S Uniform.Fields.frame Uniform.Fields.siteAtFrame
    rw [Slot.Ports.siteCode]
    exact .refl _
  have actual : S.compiled Ξ (b.screenCode k P) (b.screenAt k P) :=
    Admission.Verify.chooseCode space.wide (Slot.compiled.fixed _ space.numerical) a
      (Admission.Verify.chooseCode space.wide (Slot.compiled.fixed _ space.catalog) r
        (Slot.compiled.fixed _ space.fallback))
  change S.compiled Ξ (gateWord k (.var 0) (.var 1) u) (b.screenAt k P)
  change S.compiled Ξ (GateCode.select 1 (ScannerCode.fixedP numericalTest)
    (RootCode.gate (Admission.Verify.gateAt (RootCode.gate b.test) Admission.limit))
    (Uniform.Fields.ordinaryCode k P)) (b.screenAt k P) at actual
  rw [testEq] at actual
  unfold Uniform.Fields.ordinaryCode at actual
  rw [rawEq] at actual
  exact actual

end SiteCredit

end LeastStep

end FirstIssues
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
