import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureFamily
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 250000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)


open Source.Quote (form num)
open Library.Encode (val)
open Arithmetic.Certificate (term program)
open Arithmetic.Certificate.Majorant.NegLift
namespace InverseCost
variable {u v : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num}
variable {x y a b c d : Term n}

open Track.Batch.Numerical
open ObjectWalk
open Inputs.Archive.Links.Cert.Vault.Dynamic (reveal)
open Inputs.Archive.Links.Cert.Vault.Dynamic.Project (splitPair)
variable {f r t q u₀ g h : Term n}


def finish (g h f a b : Term n) :
    Proof [] (.imp (law g h f f g h a) (.imp (law g h f f g h b)
      (.imp (.conj (ObjectWalk.check f f g g a) (ObjectWalk.check f f g g b))
        (.conj (ObjectWalk.check f f h h a) (ObjectWalk.check f f h h b))))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  exact .conjIntro
    (run (.logical (.premise (.succ (.succ .zero)))) (withinSelf _) (withinSelf _) (withinSelf _) (.conjLeft (.logical (.premise .zero))))
    (run (.logical (.premise (.succ .zero))) (withinSelf _) (withinSelf _) (withinSelf _) (.conjRight (.logical (.premise .zero))))

theorem finishCost {g h f a b : Aux.F → Term n}
    (hg : Small g)
    (hh : Small h)
    (hf : Small f)
    (ha : Small a)
    (hb : Small b) :
    Der (fun A => .imp (law (g A) (h A) (f A) (f A) (g A) (h A) (a A)) (.imp (law (g A) (h A) (f A) (f A) (g A) (h A) (b A)) (.imp (.conj (ObjectWalk.check (f A) (f A) (g A) (g A) (a A)) (ObjectWalk.check (f A) (f A) (g A) (g A) (b A))) (.conj (ObjectWalk.check (f A) (f A) (h A) (h A) (a A)) (ObjectWalk.check (f A) (f A) (h A) (h A) (b A)))))) := by
  let σ : Aux.F → Fin 5 → Term n := fun A => (Fin.cases (g A) (Fin.cases (h A) (Fin.cases (f A) (Fin.cases (a A) (Fin.cases (b A) Fin.elim0)))))
  have p := Der.fixed (σ := σ) (finish (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
    (Fin.cases hg (Fin.cases hh (Fin.cases hf (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j))))))
  have e0 (A : Aux.F) : σ A 0 = g A := rfl
  have e1 (A : Aux.F) : σ A 1 = h A := rfl
  have e2 (A : Aux.F) : σ A 2 = f A := rfl
  have e3 (A : Aux.F) : σ A 3 = a A := rfl
  have e4 (A : Aux.F) : σ A 4 = b A := rfl
  simpa only [law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,Travel.pair,Term.subst_one,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4] using! p


theorem worldCost {f s x y : Aux.F → Term n} (hf : Small f) (hs : Small s)
    (hx : Small x) (hy : Small y) : Small (fun A => ObjectWalk.world (f A) (s A) (x A) (y A)) :=
  twoArg .pairCode hf (twoArg .pairCode hs (twoArg .pairCode hx hy))

theorem maskCost {x : Aux.F → Term n} (hx : Small x) : Small (fun A => Joint.mask (x A)) :=
  twoArg (Lists.transform (.proj 1)) hx (y := fun _ => .one) (Below.constant _)

attribute [local irreducible] Arithmetic.Certificate.term Arithmetic.Certificate.program

end InverseCost

open InverseCost ObjectWalk in
theorem inverseTestsDer {u : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num}
    {f s m q : Aux.F → Term n}
    (h : Below (fun A => formulaCode (u A))) (h' : Below (fun A => formulaCode ((u A).substN (σ A))))
    (hf : Small f) (hs : Small s) (hm : Small m) (hq : Small q) :
    Der (fun A => .imp (Joint.valid (f A) (val (form ((u A).substN (σ A)))) (s A) (m A) (q A))
      (Joint.valid (f A) (val (form (u A))) (s A) (m A) (q A))) := by
  have hg := (readVal (n := n) (codePrice h')).out.dst
  have hh := (readVal (n := n) (codePrice h)).out.dst
  have ha := worldCost hf hs hm hq
  have hb := worldCost hf (s := fun _ => Joint.probe) (Below.constant _) (maskCost hm) (maskCost hq)
  have p (z : Aux.F → Term n) (hz : Small z) :=
    (InverseCost.rules (n := n)).derive u σ
      (fun A => ⟨f A,f A,val (form ((u A).substN (σ A))),val (form (u A)),z A⟩)
      h h' (Cheap.bound ⟨hf,hf,hg,hh,hz⟩)
  exact useLaw (useLaw (finishCost hg hh hf ha hb) (p _ ha)) (p _ hb)


end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
