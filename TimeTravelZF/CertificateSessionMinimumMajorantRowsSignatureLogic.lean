import TimeTravelZF.CertificateSessionMinimumMajorantRowsSignatureBase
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

def law (g h f r t q u : Term n) :=
  Formula.imp (Internal.lower r f) (.imp (Internal.lower t g) (.imp (Internal.lower q h)
    (.imp (ObjectWalk.check f r g t u) (ObjectWalk.check f r h q u))))

def run (p : Proof Δ (law g h f r t q u₀)) (L : Proof Δ (Internal.lower r f))
    (R : Proof Δ (Internal.lower t g)) (S : Proof Δ (Internal.lower q h))
    (old : Proof Δ (ObjectWalk.check f r g t u₀)) :
    Proof Δ (ObjectWalk.check f r h q u₀) :=
  (((p.impElim L).impElim R).impElim S).impElim old

def swap {a b : Term n} (eg : Proof Δ (.eq g a)) (eh : Proof Δ (.eq h b))
    (child : Proof Δ (law a b f r t q u₀)) (L : Proof Δ (Internal.lower r f))
    (R : Proof Δ (Internal.lower t g)) (S : Proof Δ (Internal.lower q h))
    (old : Proof Δ (ObjectWalk.check f r g t u₀)) :
    Proof Δ (ObjectWalk.check f r h q u₀) := by
  exact Track.Batch.Numerical.replace (.refl _) eh.symmEq (run child L (replaceBound (.refl _) eg R)
    (replaceBound (.refl _) eh S) (Track.Batch.Numerical.replace (.refl _) eg old))


def transportCore (g h a b f r t q u : Term n)
    (e : Proof Δ (.eq g a))
    (e' : Proof Δ (.eq h b))
    (child : Proof Δ (law a b f r t q u))
    (L : Proof Δ (Internal.lower r f)) (R : Proof Δ (Internal.lower t g))
    (S : Proof Δ (Internal.lower q h)) (old : Proof Δ (ObjectWalk.check f r g t u)) :
    Proof Δ (ObjectWalk.check f r h q u) := by
  exact swap e e' child L R S old

def transportProof (g h a b f r t q u : Term n) :
    Proof [] (.imp (.eq g a) (.imp (.eq h b) (.imp (law a b f r t q u) (law g h f r t q u)))) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact transportCore g h a b f r t q u
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem transportCost {g h a b f r t q u : Aux.F → Term n}
    (hg : Small g)
    (hh : Small h)
    (ha : Small a)
    (hb : Small b)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => .imp (.eq (g A) (a A)) (.imp (.eq (h A) (b A)) (.imp (law (a A) (b A) (f A) (r A) (t A) (q A) (u A)) (law (g A) (h A) (f A) (r A) (t A) (q A) (u A))))) := by
  let σ : Aux.F → Fin 9 → Term n := fun A => (Fin.cases (g A) (Fin.cases (h A) (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0)))))))))
  have p := Der.fixed (σ := σ) (transportProof  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))
    (Fin.cases hg (Fin.cases hh (Fin.cases ha (Fin.cases hb (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j))))))))))
  have e0 (A : Aux.F) : σ A 0 = g A := rfl
  have e1 (A : Aux.F) : σ A 1 = h A := rfl
  have e2 (A : Aux.F) : σ A 2 = a A := rfl
  have e3 (A : Aux.F) : σ A 3 = b A := rfl
  have e4 (A : Aux.F) : σ A 4 = f A := rfl
  have e5 (A : Aux.F) : σ A 5 = r A := rfl
  have e6 (A : Aux.F) : σ A 6 = t A := rfl
  have e7 (A : Aux.F) : σ A 7 = q A := rfl
  have e8 (A : Aux.F) : σ A 8 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5,e6,e7,e8] using! p

def sameCore (j : Nat) (lt : j < 8) (a f r t q u : Term n)
    (_L : Proof Δ (Internal.lower r f)) (_R : Proof Δ (Internal.lower t (tagTerm j a)))
    (_S : Proof Δ (Internal.lower q (tagTerm j a))) (old : Proof Δ (ObjectWalk.check f r (tagTerm j a) t u)) :
    Proof Δ (ObjectWalk.check f r (tagTerm j a) q u) := by
  have info := expose old
  exact ObjectWalk.leaf ((Proof.conjLeft info).eqTrans (headEq _ _)) (headEq _ _) lt
    (.conjLeft (.conjRight (.conjRight info)))

def sameProof (j : Nat) (lt : j < 8) (a f r t q u : Term n) :
    Proof [] (law (tagTerm j a) (tagTerm j a) f r t q u) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact sameCore j lt a f r t q u
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem sameCost (j : Nat) (lt : j < 8) {a f r t q u : Aux.F → Term n}
    (ha : Small a)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => law (tagTerm j (a A)) (tagTerm j (a A)) (f A) (r A) (t A) (q A) (u A)) := by
  let σ : Aux.F → Fin 6 → Term n := fun A => (Fin.cases (a A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0))))))
  have p := Der.fixed (σ := σ) (sameProof j lt  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
    (Fin.cases ha (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j)))))))
  have e0 (A : Aux.F) : σ A 0 = a A := rfl
  have e1 (A : Aux.F) : σ A 1 = f A := rfl
  have e2 (A : Aux.F) : σ A 2 = r A := rfl
  have e3 (A : Aux.F) : σ A 3 = t A := rfl
  have e4 (A : Aux.F) : σ A 4 = q A := rfl
  have e5 (A : Aux.F) : σ A 5 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5] using! p

def numCore (j : Nat) (lo : 5 < j) (hi : j < 8) (a b f r t q u : Term n)
    (_L : Proof Δ (Internal.lower r f)) (_R : Proof Δ (Internal.lower t (tagTerm j a)))
    (_S : Proof Δ (Internal.lower q (tagTerm j b))) (old : Proof Δ (ObjectWalk.check f r (tagTerm j a) t u)) :
    Proof Δ (ObjectWalk.check f r (tagTerm j b) q u) := by
  have tagF := (Proof.conjLeft (expose old)).eqTrans (headEq (.numeral j) a)
  exact ObjectWalk.leaf tagF (headEq _ _) hi (noAtoms _ _ _ tagF lo)

def numProof (j : Nat) (lo : 5 < j) (hi : j < 8) (a b f r t q u : Term n) :
    Proof [] (law (tagTerm j a) (tagTerm j b) f r t q u) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact numCore j lo hi a b f r t q u
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem numCost (j : Nat) (lo : 5 < j) (hi : j < 8) {a b f r t q u : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => law (tagTerm j (a A)) (tagTerm j (b A)) (f A) (r A) (t A) (q A) (u A)) := by
  let σ : Aux.F → Fin 7 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0)))))))
  have p := Der.fixed (σ := σ) (numProof j lo hi  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
    (Fin.cases ha (Fin.cases hb (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j))))))))
  have e0 (A : Aux.F) : σ A 0 = a A := rfl
  have e1 (A : Aux.F) : σ A 1 = b A := rfl
  have e2 (A : Aux.F) : σ A 2 = f A := rfl
  have e3 (A : Aux.F) : σ A 3 = r A := rfl
  have e4 (A : Aux.F) : σ A 4 = t A := rfl
  have e5 (A : Aux.F) : σ A 5 = q A := rfl
  have e6 (A : Aux.F) : σ A 6 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5,e6] using! p

def rowCore (a b c f r t q u : Term n)
    (_L : Proof Δ (Internal.lower r f)) (_R : Proof Δ (Internal.lower t (joinCode 5 a c)))
    (_S : Proof Δ (Internal.lower q (joinCode 5 b c))) (old : Proof Δ (ObjectWalk.check f r (joinCode 5 a c) t u)) :
    Proof Δ (ObjectWalk.check f r (joinCode 5 b c) q u) := by
  have eq := splitPair (j := 4) ((Proof.conjLeft (expose old)).eqTrans (headEq _ _))
  exact Track.Batch.Numerical.replace eq.symmEq (.refl _) (makeRow _ _ _ (ObjectWalk.readRow (Track.Batch.Numerical.replace eq (.refl _) old)))

def rowProof (a b c f r t q u : Term n) :
    Proof [] (law (joinCode 5 a c) (joinCode 5 b c) f r t q u) := by
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  refine .impIntro ?_
  exact rowCore a b c f r t q u
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

theorem rowCost {a b c f r t q u : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b)
    (hc : Small c)
    (hf : Small f)
    (hr : Small r)
    (ht : Small t)
    (hq : Small q)
    (hu : Small u) :
    Der (fun A => law (joinCode 5 (a A) (c A)) (joinCode 5 (b A) (c A)) (f A) (r A) (t A) (q A) (u A)) := by
  let σ : Aux.F → Fin 8 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (c A) (Fin.cases (f A) (Fin.cases (r A) (Fin.cases (t A) (Fin.cases (q A) (Fin.cases (u A) Fin.elim0))))))))
  have p := Der.fixed (σ := σ) (rowProof  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hf (Fin.cases hr (Fin.cases ht (Fin.cases hq (Fin.cases hu (fun j => Fin.elim0 j)))))))))
  have e0 (A : Aux.F) : σ A 0 = a A := rfl
  have e1 (A : Aux.F) : σ A 1 = b A := rfl
  have e2 (A : Aux.F) : σ A 2 = c A := rfl
  have e3 (A : Aux.F) : σ A 3 = f A := rfl
  have e4 (A : Aux.F) : σ A 4 = r A := rfl
  have e5 (A : Aux.F) : σ A 5 = t A := rfl
  have e6 (A : Aux.F) : σ A 6 = q A := rfl
  have e7 (A : Aux.F) : σ A 7 = u A := rfl
  simpa only [Term.subst_one,law,ObjectWalk.check,ObjectWalk.addr,Internal.lower,tagTerm,joinCode,tl,lhs,rhs,Travel.pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,e0,e1,e2,e3,e4,e5,e6,e7] using! p


end InverseCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
