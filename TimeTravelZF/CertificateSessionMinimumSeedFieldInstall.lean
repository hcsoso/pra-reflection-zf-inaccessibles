import TimeTravelZF.CertificateSessionMinimumSeedCargoCore
import TimeTravelZF.CertificateSessionMinimumSeedFieldPrice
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

open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (Dynamic.cargoAt)
open TimeTravelZF.Inaccessible.Induction.Provenance (Frozen.rowArgs)
open Arithmetic.Certificate.Parameter


open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic.Certificate.Uniform.Fields.LaunchBase (baseVector)
set_option maxHeartbeats 1600000

def items (k : Nat) : Formula 29 :=
  rows k (.var 21) (.var 27) (.var 0) (.var 1) (.var 10) (.var 17) (.var 18)
    (.var 13) (.var 14) (.var 15) (.var 16)

theorem itemsSub (k : Nat) (σ : Fin 29 → Term n) :
    (items k).subst σ = rows k (σ 21) (σ 27) (σ 0) (σ 1) (σ 10) (σ 17) (σ 18)
      (σ 13) (σ 14) (σ 15) (σ 16) := by
  let args := Frozen.rowArgs (Term.var (n := 29) 21) (.var 0) (.var 1) (.var 20) (.var 27) (.var 17)
    (.var 18) (.var 10) (.var 19) (.var 13) (.var 14) (.var 15) (.var 16)
  change (Arithmetic.Certificate.FamilyCode.right (Dynamic.rows (.zero 1) (.zero 3) k args)).subst σ = _
  rw [Dynamic.subR, Dynamic.subRows]
  rfl

def fieldScope (f : Term n) :=
  DiagonalRead.accepts (size (Env.obj (field 11 emptyFrame))) f

def initial (k : Nat) (c a table : Term n) :=
  let g := Launch.root k c a
  let src := Batch.Mixed.now k (.zero 3) g .zero
  let B := SeedInput.prior k g
  rows k (header g).budget table src.log src.board B.log (Labels.initial k (.zero 3) g)
    Journal.blanks emptyFrame B.ctx B.xs B.cs

def installField (k : Nat) (c a table f : Term n)
    (old : Proof Δ (initial k c a table))
    (scope : Proof Δ (fieldScope f))
    (cost : Proof Δ (Internal.lower c (.unary .succ (required f)))) :
    let g := Launch.root k c a
    let src := Batch.Mixed.now k (.zero 3) g .zero
    let B := (SeedInput.prior k g).append k g f
    Proof Δ (rows k (header g).budget table src.log src.board B.log (Labels.initial k (.zero 3) g)
      Journal.blanks emptyFrame B.ctx B.xs B.cs) := by
  let g := Launch.root k c a
  have enlarge {v q : Term n} (h : Proof Δ (Internal.lower v q)) :
      Proof Δ (Internal.lower (.unary .succ v) q) := withinPrev (incBound h)
  have bound := replaceBound (readRoot k c a).budget.symmEq (.refl _) (enlarge (enlarge (enlarge cost)))
  have ticket := issue (m₀ := 10) (log := (SeedInput.prior k g).log)
    (labels := Labels.initial k (.zero 3) g) (tape := Journal.blanks) (table := table)
    (by decide) (seedPair k (.zero 3) c a) (fieldLive k g) scope bound
  exact insert (extend _ old) ticket

def fieldLaw (k : Nat)
    (init : ∀ {Γ : List (Formula 4)}, Proof Γ (Internal.lower (.var 2) (.numeral 35)) →
      Proof Γ (initial k (.var 2) (.var 1) (.var 3))) :
    Proof [] (.imp (Internal.lower (.var 2) (.numeral 35)) (.imp (fieldScope (.var 0))
      (.imp SeedLaunch.fieldPrice ((items k).subst (baseVector k))))) := by
  rw [itemsSub]
  refine .impIntro (.impIntro (.impIntro ?_))
  exact installField k (.var 2) (.var 1) (.var 3) (.var 0)
    (init (.logical (.premise (.succ (.succ .zero)))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end BaseProof
end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed
