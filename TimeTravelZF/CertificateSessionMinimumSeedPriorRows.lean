import TimeTravelZF.CertificateSessionMinimumSeedCargoRecords
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Travel TreeScan.Travel.Grid TreeScan.Travel.Agreement
open ProofTree ProofTree.Depth Ledger Inputs Inputs.Archive Inputs.Archive.Links
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Travel (snoc)
open TimeTravelZF.Inaccessible.Induction.Transfer
variable {n k : Nat} {Δ : List (Formula n)}
variable {N table p b log labels tape y f x c ctx xs cs z u l a d shelf : Term n}

open TimeTravelZF.Inaccessible.Induction (NumericBridge.Position)
open TimeTravelZF.Inaccessible.Induction.NumericBridge (Tower.price)
open Travel.Funding (required)
open ObjectWalk (DiagonalRead.accepts)
variable {T : Signed.Formula} {ts : List (Term n)}


open History.Generate History.Generate.Command.Launch
open Reindex (emptyFrame compiledTable)
namespace BaseProof

open Arithmetic.Certificate.Uniform.Fields
open TimeTravelZF.Inaccessible.Induction.NumericBridge

open TreeScan.Travel.Birth (boundedEdge)
open TreeScan.ClosedUse (form)
set_option pp.maxSteps 280
set_option maxHeartbeats 650000

def positionAt (k : Nat) (pol : Program 3) (c a : Term n) :=
  let src := Batch.Mixed.now k pol (Launch.root k c a) .zero
  snapshot k src.log src.board

def atStart (pol : Program 3) (c a : Term n) {i₀ : Nat} (lt : i₀ < k) :
    Proof Δ (geometric k (Labels.initial k pol (Launch.root k c a)) (positionAt k pol c a) i₀) := by
  let g := Launch.root k c a
  let src := Batch.Mixed.now k pol g .zero
  let ar := Supply.archive k src.log
  have phys := data (Δ := Δ) k pol c a
  have aligned := align (Δ := Δ) k pol c a
  have tag := Labels.BankTrace.replaceSlot (Labels.seeded (.conjLeft aligned)) (.conjRight aligned)
  have bound : Proof Δ (slotBound k (.numeral i₀)) := Raise.numeralLe (i₀+1) k lt
  have live := Permanent.within src.board bound
  have diag := MixedDiagonal.beginAt (Δ := Δ) k pol g
  have hi := Prefix.Check.live ar phys.hi
  have here := Prefix.Check.live ar live
  exact .conjIntro (Depth.Color.Checked.read diag hi)
    (.conjIntro (.conjIntro hi (Prefix.Check.tagged ar phys.hi phys.insert tag))
    (.conjIntro (Depth.Color.Checked.read diag here)
    (.conjIntro (.conjIntro here (Prefix.Check.permanent ar src.board bound))
      (Prefix.Check.edge ar phys.hi live (phys.low bound)))))

def adjacentAtStart (pol : Program 3) (c a : Term n) {i₀ : Nat} (lt : i₀+1 < k) :
    Proof Δ (boundedEdge (positionAt k pol c a) (.numeral i₀) (.numeral (i₀+1))) := by
  have phys := data (Δ := Δ) k pol c a
  have lo : Proof Δ (slotBound k (.numeral i₀)) := Raise.numeralLe (i₀+1) k (by omega)
  have hi : Proof Δ (slotBound k (.numeral (i₀+1))) := Raise.numeralLe (i₀+2) k lt
  exact Prefix.Check.edge _ (Permanent.within _ lo) (Permanent.within _ hi)
    (phys.chain hi (withinSelf _))

def priceAt (k : Nat) (q : Request) (c a : Term n)
    (h : Proof Δ (Internal.lower c (.numeral 35))) :
    Proof Δ (Internal.lower (header (Launch.root k c a)).budget (.unary .succ (required (form q.body)))) := by
  have upper := Proof.conjRight (quoteRank (Δ := Δ) q.body)
  have room := Raise.numeralLe (Δ := Δ) _ _ q.cost
  have cover := extendBound h (incBound (extendBound room (incBound upper)))
  exact replaceBound (Launch.readRoot k c a).budget.symmEq
    (.refl _) (withinNext (withinNext (withinNext cover)))

def ticketAt (j : Nat) (pol : Program 3) (c a table log : Term n) (i : Nat) (r : Request) (tape : Term n)
    (le : i ≤ j) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    let k := j+1
    let g := Launch.root k c a
    let src := Batch.Mixed.now k pol g .zero
    Proof Δ (Loaded.ok k (header g).budget table src.log src.board (Journal.put j i r g log)
      (Labels.initial k pol g) tape (Journal.slotFrame j i) (.neg r.body) (Journal.get j i r g log)) :=
  Loaded.issue (A₀ := r.body) (m₀ := r.index) (k := j+1) (table := table)
    (labels := Labels.initial (j+1) pol (Launch.root (j+1) c a))
    (log := log) (tape := tape) (y := Journal.slotFrame j i) r.large (seedPair (j+1) pol c a)
    (envAt (r.index+1) j (Launch.root (j+1) c a) le)
    (r.fit (older j Reindex.emptyFrame i) (.numeral i)) (priceAt (j+1) r c a cash)

def recorded (j : Nat) (pol : Program 3) (c a table tape : Term n) (i h : Nat) :=
  let k := j+1
  let g := Launch.root k c a
  let src := Batch.Mixed.now k pol g .zero
  callbacks k (header g).budget table src.log src.board (Journal.book j g h)
    (Labels.initial k pol g) tape (Journal.slotFrame j i) (Journal.pairAt j i g)

def installed (j : Nat) (pol : Program 3) (c a table tape : Term n) (i h : Nat)
    (lt : i < h) (cap : h ≤ j+1) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    Proof Δ (recorded j pol c a table tape i h) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases same : i = h
    · subst h
      let g := Launch.root (j+1) c a
      have l := ticketAt (Δ := Δ) j pol c a table (Journal.book j g i) i .roofs tape (by omega) cash
      have r := ticketAt (Δ := Δ) j pol c a table (Journal.put j i .roofs g (Journal.book j g i)) i .collection tape (by omega) cash
      exact .conjIntro (Journal.continueAt j i .collection g l) r
    · have prev := ih (by omega) (by omega)
      let g := Launch.root (j+1) c a
      unfold recorded callbacks at prev
      dsimp only at prev
      exact .conjIntro
        (Journal.continueAt j h .collection g (Journal.continueAt j h .roofs g (.conjLeft prev)))
        (Journal.continueAt j h .collection g (Journal.continueAt j h .roofs g (.conjRight prev)))

def priorSlots (j : Nat) (c a table : Term n) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    let k := j+1
    let g := Launch.root k c a
    let src := Batch.Mixed.now k (.zero 3) g .zero
    let d := Journal.blueprint j
    Proof Δ (rootChecks j (header g).budget table src.log src.board (Loaded.read g d.log)
      (Labels.initial k (.zero 3) g) Journal.blanks (fun i => (d.parts i).readAt g)) := by
  let g := Launch.root (j+1) c a
  refine geometryRoot (r₀ := fun i => ((Journal.plan j).entries i).readAt g)
    (fun i _ => atSlot g j (Journal.plan j) i)
    (fun _ h => atStart _ _ _ (Nat.lt_succ_of_le h))
    (fun _ h => adjacentAtStart _ _ _ (Nat.succ_lt_succ h)) ?_
  intro i hi
  change Proof Δ (callbacks _ _ _ _ _ (Loaded.read g (Journal.plan j).log) _ _
    _ (((Journal.plan j).entries i).readAt g))
  rw [Journal.logEq,Journal.responsesEq]
  exact installed j (.zero 3) c a table Journal.blanks i (j+1) (by omega) (Nat.le_refl _) cash

def priorRows (k : Nat) (c a table : Term n) (cash : Proof Δ (Internal.lower c (.numeral 35))) :
    let g := Launch.root k c a
    let src := Batch.Mixed.now k (.zero 3) g .zero
    let B := SeedInput.prior k g
    Proof Δ (rows k (header g).budget table src.log src.board B.log (Labels.initial k (.zero 3) g)
      Journal.blanks emptyFrame B.ctx B.xs B.cs) := by
  cases k with
  | zero => exact ArithmeticSeed.empty _ _ _ _ _ _ _ _ _
  | succ j =>
    let g := Launch.root (j+1) c a
    let d := Journal.blueprint j
    have val := congrArg Item.value (readRootItem g j d.parts)
    have cert := congrArg Item.cert (readRootItem g j d.parts)
    simp only [Item.readAt] at val cert
    dsimp only [SeedInput.prior,Journal.startImage,image]
    rw [readBase,readSingle,readSingle,val,cert]
    exact Loaded.singleton (certifyRoot (priorSlots j c a table cash))

end BaseProof
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
