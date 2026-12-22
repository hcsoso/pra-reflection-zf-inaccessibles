import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureLogic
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
set_option maxHeartbeats 4200000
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

def negCore (a b f r t q u : Term n)
    (child : Proof Δ (law a b (tl f) r t q u))
    (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t (tagTerm 8 a)))
    (S : Proof Δ (Internal.lower q (tagTerm 8 b))) (old : Proof Δ (ObjectWalk.check f r (tagTerm 8 a) t u)) :
    Proof Δ (ObjectWalk.check f r (tagTerm 8 b) q u) := by
  have eq := reveal (j := 7) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNeg left R (Track.Batch.Numerical.replace eq (.refl _) old)
  exact Track.Batch.Numerical.replace eq.symmEq (.refl _) (makeNeg left S (run child
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def negProof (a b f r t q u : Term n) :
    Proof [] (.imp (law a b (tl f) r t q u) (law (tagTerm 8 a) (tagTerm 8 b) f r t q u)) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact negCore a b f r t q u
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem negCost {a b f r t q u : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => .imp (law (a A) (b A) (tl (f A)) (r A) (t A) (q A) (u A)) (law (tagTerm 8 (a A)) (tagTerm 8 (b A)) (f A) (r A) (t A) (q A) (u A))) := by
  let σ : Aux.F → Fin 7 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0)))))))
  have p := Der.fixed (σ := σ) (negProof  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
    (Fin.cases ha (Fin.cases hb (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j))))))))
  have e0 (A : Aux.F) : σ A 0 = a A := rfl
  have e1 (A : Aux.F) : σ A 1 = b A := rfl
  have e2 (A : Aux.F) : σ A 2 = f A := rfl
  have e3 (A : Aux.F) : σ A 3 = r A := rfl
  have e4 (A : Aux.F) : σ A 4 = t A := rfl
  have e5 (A : Aux.F) : σ A 5 = q A := rfl
  have e6 (A : Aux.F) : σ A 6 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5,e6] using! p

def objCore (a b f r t q u : Term n)
    (child : Proof Δ (law a b (tl f) (.unary .pred r) (.unary .pred t) (.unary .pred q) u))
    (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t (tagTerm 10 a)))
    (S : Proof Δ (Internal.lower q (tagTerm 10 b))) (old : Proof Δ (ObjectWalk.check f r (tagTerm 10 a) t u)) :
    Proof Δ (ObjectWalk.check f r (tagTerm 10 b) q u) := by
  have eq := reveal (j := 9) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readObject left R (Track.Batch.Numerical.replace eq (.refl _) old)
  exact Track.Batch.Numerical.replace eq.symmEq (.refl _) (makeObject left S (run child
    (Birth.predLower (extendBound left (bodySmaller _ _)))
    (Birth.predLower (extendBound R (bodySmaller _ _)))
    (Birth.predLower (extendBound S (bodySmaller _ _))) inner))

def objProof (a b f r t q u : Term n) :
    Proof [] (.imp (law a b (tl f) (.unary .pred r) (.unary .pred t) (.unary .pred q) u) (law (tagTerm 10 a) (tagTerm 10 b) f r t q u)) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact objCore a b f r t q u
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem objCost {a b f r t q u : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => .imp (law (a A) (b A) (tl (f A)) (.unary .pred (r A)) (.unary .pred (t A)) (.unary .pred (q A)) (u A)) (law (tagTerm 10 (a A)) (tagTerm 10 (b A)) (f A) (r A) (t A) (q A) (u A))) := by
  let σ : Aux.F → Fin 7 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0)))))))
  have p := Der.fixed (σ := σ) (objProof  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
    (Fin.cases ha (Fin.cases hb (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j))))))))
  have e0 (A : Aux.F) : σ A 0 = a A := rfl
  have e1 (A : Aux.F) : σ A 1 = b A := rfl
  have e2 (A : Aux.F) : σ A 2 = f A := rfl
  have e3 (A : Aux.F) : σ A 3 = r A := rfl
  have e4 (A : Aux.F) : σ A 4 = t A := rfl
  have e5 (A : Aux.F) : σ A 5 = q A := rfl
  have e6 (A : Aux.F) : σ A 6 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5,e6] using! p

def bindNumCore (a b f r t q u : Term n)
    (child : Proof Δ (law a b (tl f) r t q u))
    (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t (tagTerm 11 a)))
    (S : Proof Δ (Internal.lower q (tagTerm 11 b))) (old : Proof Δ (ObjectWalk.check f r (tagTerm 11 a) t u)) :
    Proof Δ (ObjectWalk.check f r (tagTerm 11 b) q u) := by
  have eq := reveal (j := 10) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := readNumber left R (Track.Batch.Numerical.replace eq (.refl _) old)
  exact Track.Batch.Numerical.replace eq.symmEq (.refl _) (makeNumber left S (run child
    (withinPrev (extendBound left (bodySmaller _ _)))
    (withinPrev (extendBound R (bodySmaller _ _)))
    (withinPrev (extendBound S (bodySmaller _ _))) inner))

def bindNumProof (a b f r t q u : Term n) :
    Proof [] (.imp (law a b (tl f) r t q u) (law (tagTerm 11 a) (tagTerm 11 b) f r t q u)) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact bindNumCore a b f r t q u
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem bindNumCost {a b f r t q u : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => .imp (law (a A) (b A) (tl (f A)) (r A) (t A) (q A) (u A)) (law (tagTerm 11 (a A)) (tagTerm 11 (b A)) (f A) (r A) (t A) (q A) (u A))) := by
  let σ : Aux.F → Fin 7 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0)))))))
  have p := Der.fixed (σ := σ) (bindNumProof  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
    (Fin.cases ha (Fin.cases hb (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j))))))))
  have e0 (A : Aux.F) : σ A 0 = a A := rfl
  have e1 (A : Aux.F) : σ A 1 = b A := rfl
  have e2 (A : Aux.F) : σ A 2 = f A := rfl
  have e3 (A : Aux.F) : σ A 3 = r A := rfl
  have e4 (A : Aux.F) : σ A 4 = t A := rfl
  have e5 (A : Aux.F) : σ A 5 = q A := rfl
  have e6 (A : Aux.F) : σ A 6 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5,e6] using! p

def bothCore (a b c d f r t q u : Term n)
    (l : Proof Δ (law a b (lhs f) r t q u))
    (right : Proof Δ (law c d (rhs f) r t q u))
    (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t (joinCode 9 a c)))
    (S : Proof Δ (Internal.lower q (joinCode 9 b d))) (old : Proof Δ (ObjectWalk.check f r (joinCode 9 a c) t u)) :
    Proof Δ (ObjectWalk.check f r (joinCode 9 b d) q u) := by
  have eq := splitPair (j := 8) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  have left := replaceBound (.refl _) eq L
  have inner := ObjectWalk.readBoth left R (Track.Batch.Numerical.replace eq (.refl _) old)
  exact Track.Batch.Numerical.replace eq.symmEq (.refl _) (ObjectWalk.makeBoth left S
    (run l (withinPrev (extendBound left (leftSmaller _ _ _)))
      (withinPrev (extendBound R (leftSmaller _ _ _)))
      (withinPrev (extendBound S (leftSmaller _ _ _))) (.conjLeft inner))
    (run right (withinPrev (extendBound left (rightSmaller _ _ _)))
      (withinPrev (extendBound R (rightSmaller _ _ _)))
      (withinPrev (extendBound S (rightSmaller _ _ _))) (.conjRight inner)))

def bothProof (a b c d f r t q u : Term n) :
    Proof [] (.imp (law a b (lhs f) r t q u) (.imp (law c d (rhs f) r t q u) (law (joinCode 9 a c) (joinCode 9 b d) f r t q u))) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact bothCore a b c d f r t q u
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem bothCost {a b c d f r t q u : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b)
    (hc : Small c)
    (hd : Small d)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => .imp (law (a A) (b A) (lhs (f A)) (r A) (t A) (q A) (u A)) (.imp (law (c A) (d A) (rhs (f A)) (r A) (t A) (q A) (u A)) (law (joinCode 9 (a A) (c A)) (joinCode 9 (b A) (d A)) (f A) (r A) (t A) (q A) (u A)))) := by
  let σ : Aux.F → Fin 9 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (c A) (Fin.cases (d A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0)))))))))
  have p := Der.fixed (σ := σ) (bothProof  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hd (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j))))))))))
  have e0 (A : Aux.F) : σ A 0 = a A := rfl
  have e1 (A : Aux.F) : σ A 1 = b A := rfl
  have e2 (A : Aux.F) : σ A 2 = c A := rfl
  have e3 (A : Aux.F) : σ A 3 = d A := rfl
  have e4 (A : Aux.F) : σ A 4 = f A := rfl
  have e5 (A : Aux.F) : σ A 5 = r A := rfl
  have e6 (A : Aux.F) : σ A 6 = t A := rfl
  have e7 (A : Aux.F) : σ A 7 = q A := rfl
  have e8 (A : Aux.F) : σ A 8 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5,e6,e7,e8] using! p


end InverseCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
