import TimeTravelZF.BoundaryTIProvenanceFrozenResponse
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.execute)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least (Initial.physicalPair)
open Stopping
variable {k : Nat} {N p b a l r : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch (Roofs.write Roofs.tick)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History (Header Row ready)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate (Command.pointer)
variable {tab : Term n} {cfg : Header n} {src : Row n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch
open Deduction Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (pageFuel)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (Loaded.quoteRank)
open Nested.Shelf.Store (pageOf)
open Travel.Funding (required)
variable {v q : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected (identifyPage)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Service.mode Service.large Service.Regular.clear)
open Nested.Shelf (note)
open Cert.Vault.Special.Support.Check (which)
open TreeScan.Travel.Grid
open Nested.Shelf (levelAt amountAt historyA historyB)
open Travel.Inputs.Annotation (keyDot markDot)
open History.Insertion (callRow recallReady)
open ProofTree.Move (proofAt)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (carriedAt cargo cargoReply carryCycle extendShelf filesAt filtered)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth (fundedPages)
variable {M : Transfer.Funded.Model} {scanner : Program 3} {input labels tape shelf : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed (physical)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.BankTrace
open History History.Generate
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.initial)
variable {dst : Row n} {tags : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.baseCode Labels.tape Labels.startTape)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals (Batch.Mixed.reg Batch.Mixed.tick Batch.Mixed.now Batch.Mixed.beginSafe)
variable {pol : Program 3}

open Command.Launch Command.Launch.BankSeed Command.Launch.BankSeed.Numerals
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller (Labels.seeded)

open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks, advanceSafe → advanceBoot, read → readBoot
variable {idx : Term n}


namespace Restart.Cutoff
open HistoryInduction (Family member more progressive nonempty)
set_option maxHeartbeats 4000000


def tapeAt (k : Nat) (pol : Program 3) (g idx : Term n) := (now k pol g idx).tape

theorem tapeSub (σ : Fin n → Term m) (k : Nat) (pol : Program 3) (g idx : Term n) :
    (tapeAt k pol g idx).subst σ = tapeAt k pol (g.subst σ) (idx.subst σ) := by
  simp only [tapeAt,now,Generate.decode,reg,fst,snd,Term.subst_unary,Term.subst_binary]

theorem tapeRen (σ : Fin n → Fin m) (k : Nat) (pol : Program 3) (g idx : Term n) :
    (tapeAt k pol g idx).rename σ = tapeAt k pol (g.rename σ) (idx.rename σ) := by
  simp only [tapeAt,now,Generate.decode,reg,fst,snd,Term.rename_unary,Term.rename_binary]

def recordAt (k : Nat) (pol : Program 3) (g : Term n) : Formula (n+2) :=
  .eq (.var 1) (tapeAt k pol (rise (rise g)) (.var 0))

def path (k : Nat) (pol : Program 3) (b g idx : Term n) :=
  Formula.conj (.eq (.binary (game k).legal (.unary .succ b) (tapeAt k pol g idx)) .one)
    (.eq (.binary Inaccessible.proper (tapeAt k pol g idx) (tapeAt k pol g (.unary .succ idx))) .one)

def infinite (k : Nat) (pol : Program 3) (b g : Term n) :=
  Formula.all (path k pol (rise b) (rise g) (.var 0))

def atIndex (h : Proof Δ (infinite k pol b g)) (idx : Term n) :
    Proof Δ (path k pol b g idx) := by
  have v := Proof.allElim idx h
  simp only [Formula.instantiate,path,Formula.subst,Term.subst_binary,Term.subst_one,
    Term.subst_unary,tapeSub,dropRise,Term.subst,Fin.cases_zero] at v
  exact v


def exhibit (σ : Fin n → Term m) {Γ : List (Formula m)} {j : Term m}
    (h : Proof Γ (path k pol (b.subst σ) (g.subst σ) j)) :
    HistoryInduction.Proof (language k) Γ
      (Annotated.valid k b (recordAt k pol g) σ (tapeAt k pol (g.subst σ) j) j) := by
  refine .arithmetic (.conjIntro (.conjLeft h) ?_)
  simp only [recordAt,Formula.subst,tapeSub,rise,Term.subst_rename,
    Annotated.put,Term.subst,Fin.cases_zero]
  exact .refl _

theorem liftPath (k : Nat) (pol : Program 3) (b g : Term n) :
    (infinite k pol b g).weaken = infinite k pol (rise b) (rise g) := by
  have r (z : Term n) :
      (rise z).rename (Fin.cases 0 (fun i => i.succ.succ)) = rise (rise z) := by
    unfold rise
    rw [← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename,
      ← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename]
    rfl
  simp only [infinite,path,Formula.weaken,Formula.rename,Term.rename_binary,Term.rename_unary,
    Term.rename_one,tapeRen,r,Term.rename,Fin.cases_zero]

def impossible (k : Nat) (pol : Program 3) (b g : Term n) :
    HistoryInduction.Proof (language k) Δ (infinite k pol b g).neg := by
  let A := infinite k pol b g
  let P := recordAt k pol g
  let Γ := A :: Δ
  refine .impIntro (HistoryInduction.refute (language k) (Annotated.family b P)
    (Annotated.beginAt (exhibit Term.var (j := .zero) ?_)) (Annotated.advance ?_))
  · rw [Term.subst_var,Term.subst_var]
    exact atIndex (.logical (.premise .zero)) _
  · let Ξ := Annotated.source k b P Γ
    have whole : Proof Ξ A.weaken.weaken := .logical (.premise (.succ (.succ .zero)))
    unfold A at whole
    rw [liftPath,liftPath] at whole
    have eq : Proof Ξ P := .logical (.premise .zero)
    have next := Proof.conjRight (atIndex whole (.var 0))
    have strict := (mapTwo Inaccessible.proper eq (.refl _)).eqTrans next
    have paramsEq (z : Term n) : z.subst (Annotated.params n) = rise (rise z) := by
      unfold rise
      rw [← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename]
      rfl
    have h := atIndex whole (.unary .succ (.var 0))
    rw [← paramsEq,← paramsEq] at h
    have v := exhibit (b := b) (g := g) (Annotated.params n) h
    rw [paramsEq] at v
    exact Annotated.extend strict v




theorem rootSub (σ : Fin n → Term m) (k : Nat) (c a : Term n) :
    (Launch.root k c a).subst σ = Launch.root k (c.subst σ) (a.subst σ) := by
  simp only [Launch.root,Launch.packInput,Launch.limit,Launch.amount,BankSeed.log,BankSeed.board,
    BankSeed.before,BankSeed.priorPages,BankSeed.tape,BankSeed.births,Permanent.insert,
    insertLabel,level,pages,Permanent.second,Permanent.first,opening,Permanent.table,afterBirth,
    enlarged,Permanent.glue,Permanent.arrows,roofLabel,Target.savedPage,chargedBody,Target.body,
    Target.pair,parts,companions,addMove,Action.tag,Source.cell,Permanent.roof,Permanent.batch,Travel.pair,fst,snd,
    Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,numberSubst]
  all_goals rfl

theorem rootRise (k : Nat) (c a : Term n) :
    rise (Launch.root k c a) = Launch.root k (rise c) (rise a) := by
  unfold rise
  rw [← Term.subst_var ((Launch.root k c a).rename _), Term.subst_rename,rootSub]
  simp only [← Term.subst_rename,Term.subst_var]

def failure (k : Nat) (pol : Program 3) (g : Term n) :=
  Formula.ex (Inputs.passes (checks k pol) (.var 0) (rise g)).neg

def allowed (h : Proof Δ (failure k pol g).neg) (idx : Term n) :
    Proof Δ (Inputs.passes (checks k pol) idx g) := by
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd
    (.impElim (PRA.under _ h) (.exIntro idx ?_))))
  simp only [Formula.instantiate,Formula.neg,Formula.subst,Inputs.passes,Inputs.bad,
    Term.subst_binary,Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
  exact .logical (.premise .zero)

def pathFrom (h : Proof Δ (Inputs.passes (checks k pol) (.unary .succ idx) (Launch.root k c a))) :
    Proof Δ (path k pol (Launch.amount c) (Launch.root k c a) idx) := by
  have prev := Proof.conjLeft (reached (Inputs.previous h))
  have next := advanceBoot (policy := pol) prev (readBoot (Inputs.lastTest h))
  have eq := (Launch.readRoot (Δ := Δ) k c a).budget
  exact .conjIntro ((mapTwo (game k).legal eq.symmEq (.refl _)).eqTrans
    (Permanent.legal (.conjLeft (.conjLeft prev))))
    ((mapTwo Inaccessible.proper (.refl _) (Proof.conjRight next).symmEq).eqTrans (properSnoc _ _))

def missed (k : Nat) (pol : Program 3) (c a : Term n) :
    HistoryInduction.Proof (language k) Δ (failure k pol (Launch.root k c a)) := by
  refine .mp (.arithmetic (.peirce (B := .falsum))) (.impIntro ?_)
  refine .mp (.arithmetic (.impIntro (.absurd (.logical (.premise .zero)))))
    (.mp (impossible k pol (Launch.amount c) (Launch.root k c a)) (.arithmetic (.allIntro ?_)))
  let A := (failure k pol (Launch.root k c a)).neg
  have no : Proof (A.weaken :: Δ.map Formula.weaken) A.weaken := .logical (.premise .zero)
  have lift : A.weaken = (failure k pol (rise (Launch.root k c a))).neg := by
    simp only [A,failure,Inputs.passes,Inputs.bad,Formula.neg,Formula.weaken,Formula.rename,Term.rename_binary,
      Term.rename_zero,Term.rename,Fin.cases_zero]
    have r (z : Term n) :
        (rise z).rename (Fin.cases 0 (fun i => i.succ.succ)) = rise (rise z) := by
      unfold rise
      rw [← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename,
        ← Term.subst_var ((z.rename _).rename _),Term.subst_rename,Term.subst_rename]
      rfl
    rw [r]
  have stop : Proof (A.weaken :: Δ.map Formula.weaken) (failure k pol (rise (Launch.root k c a))).neg := lift ▸ no
  rw [rootRise] at stop
  rw [rootRise]
  simp only [Launch.amount,rise,Term.rename_unary]
  exact pathFrom (allowed stop (.unary .succ (.var 0)))

end Restart.Cutoff

end TimeTravelZF.Inaccessible.Induction.Provenance
