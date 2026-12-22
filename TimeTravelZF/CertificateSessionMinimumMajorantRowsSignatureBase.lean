import TimeTravelZF.CertificateSessionMinimumMajorantRowsPair
import TimeTravelZF.CertificateSessionMinimumMajorantRowsNegStep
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
set_option maxHeartbeats 180000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)


open Source.Quote (form num)
open Library.Encode (val)
open Arithmetic.Certificate (term program)
open Arithmetic.Certificate.Majorant.NegLift
namespace SignatureCost
variable {u v : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num}
variable {x y a b c d : Term n}
def payload (A : Aux.F) : Program 2 :=
  match form A with
  | .comp _ (.cons _ (.cons p .nil)) => p
  | _ => .zero 2

theorem shape (A : Aux.F) : form A = Lowering.fixed (NegLift.tag A) (payload A) := by
  cases A <;> rfl

theorem price {j : Nat} {p : Aux.F → Program 2} (h : Priced (fun A => Lowering.fixed j (p A))) :
    Priced p := by
  apply h.congr
  intro A
  exact Nat.le_of_lt (Nat.lt_trans left (Nat.lt_trans Arithmetic.Certificate.Majorant.right (Nat.lt_trans Arithmetic.Certificate.Majorant.right
    (Nat.lt_trans Arithmetic.Certificate.Majorant.right Arithmetic.Certificate.Majorant.right))))

theorem tagSub (A : Aux.F) (s : Nat → Aux.Num) :
    NegLift.tag (A.substN s) = NegLift.tag A := by cases A <;> rfl

theorem unpack {j : Nat} (he : ∀ A, NegLift.tag (u A) = j) (h : NegLift.Syntax u) :
    Equal (fun A => val (n := n) (form (u A))) (fun A => tagTerm j (val (payload (u A)))) := by
  have e : (fun A => form (u A)) = fun A => Lowering.fixed j (payload (u A)) := by
    funext A
    exact (shape _).trans (by rw [he A])
  have p := codePrice h
  rw [e] at p
  change Equal (fun A => val ((fun A => form (u A)) A)) _
  rw [e]
  exact (readTag j (readVal (price p))).out

def atom (j : Nat) (lo : j < 8) (a b : Term n) :
    Proof [] (compatible (tagTerm j a) (tagTerm j b)) := by
  have small := Raise.numeralLe (n := n) (Δ := []) j 7 (Nat.le_of_lt_succ lo)
  have l := headEq (Δ := []) (.numeral j) a
  have r := headEq (Δ := []) (.numeral j) b
  have p := Signature.atom (replaceBound (.refl _) l.symmEq small)
  have q := Signature.atom (replaceBound (.refl _) r.symmEq small)
  exact .conjIntro ((Proof.conjLeft p).eqTrans ((mapTwo .nodeCode (l.eqTrans r.symmEq)
    (.refl _)).eqTrans (Proof.conjLeft q).symmEq))
    ((Proof.conjRight p).eqTrans (Proof.conjRight q).symmEq)

def untag (j : Nat) (hj : j = 8 ∨ 10 ≤ j) (a b : Term n) :
    Proof [] (.imp (compatible a b) (compatible (tagTerm j a) (tagTerm j b))) := by
  by_cases e : j = 8
  · subst j; exact .impIntro (Signature.negate (.logical (.premise .zero)))
  exact .impIntro (Signature.bind (Raise.numeralLe 10 j (hj.resolve_left e)) (.logical (.premise .zero)))

def pairUp (a b c d : Term n) :
    Proof [] (.imp (compatible a b) (.imp (compatible c d)
      (compatible (joinCode 9 a c) (joinCode 9 b d)))) :=
  .impIntro (.impIntro (Signature.both (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def link (x y a b : Term n) :
    Proof [] (.imp (.eq x a) (.imp (.eq y b) (.imp (compatible a b) (compatible x y)))) :=
  .impIntro (.impIntro (.impIntro (Links.join
    (formulaEq (.logical (.premise (.succ (.succ .zero)))))
    (Links.join (.logical (.premise .zero)) (formulaEq (Proof.symmEq (.logical (.premise (.succ .zero)))))))))


theorem atomCost (j : Nat) (lo : j < 8) {a b : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b) :
    Der (fun A => compatible (tagTerm j (a A)) (tagTerm j (b A))) := by
  let σ : Aux.F → Fin 2 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) Fin.elim0))
  have p := Der.fixed (σ := σ) (atom j lo (.var 0) (.var 1))
    (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j)))
  simpa only [compatible,Links.shape,Denials.rank,tagTerm,joinCode,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

theorem tagCost (j : Nat) (hj : j = 8 ∨ 10 ≤ j) {a b : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b) :
    Der (fun A => .imp (compatible (a A) (b A)) (compatible (tagTerm j (a A)) (tagTerm j (b A)))) := by
  let σ : Aux.F → Fin 2 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) Fin.elim0))
  have p := Der.fixed (σ := σ) (untag j hj (.var 0) (.var 1))
    (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j)))
  simpa only [compatible,Links.shape,Denials.rank,tagTerm,joinCode,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

theorem pairCost {a b c d : Aux.F → Term n}
    (ha : Small a)
    (hb : Small b)
    (hc : Small c)
    (hd : Small d) :
    Der (fun A => .imp (compatible (a A) (b A)) (.imp (compatible (c A) (d A)) (compatible (joinCode 9 (a A) (c A)) (joinCode 9 (b A) (d A))))) := by
  let σ : Aux.F → Fin 4 → Term n := fun A => (Fin.cases (a A) (Fin.cases (b A) (Fin.cases (c A) (Fin.cases (d A) Fin.elim0))))
  have p := Der.fixed (σ := σ) (pairUp (.var 0) (.var 1) (.var 2) (.var 3))
    (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases hd (fun j => Fin.elim0 j)))))
  simpa only [compatible,Links.shape,Denials.rank,tagTerm,joinCode,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

theorem linkCost {x y a b : Aux.F → Term n}
    (hx : Small x)
    (hy : Small y)
    (ha : Small a)
    (hb : Small b) :
    Der (fun A => .imp (.eq (x A) (a A)) (.imp (.eq (y A) (b A)) (.imp (compatible (a A) (b A)) (compatible (x A) (y A))))) := by
  let σ : Aux.F → Fin 4 → Term n := fun A => (Fin.cases (x A) (Fin.cases (y A) (Fin.cases (a A) (Fin.cases (b A) Fin.elim0))))
  have p := Der.fixed (σ := σ) (link (.var 0) (.var 1) (.var 2) (.var 3))
    (Fin.cases hx (Fin.cases hy (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j)))))
  simpa only [compatible,Links.shape,Denials.rank,tagTerm,joinCode,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Arithmetic.Certificate.Pattern.substNum,Term.subst,σ,Fin.cases_zero,Fin.cases_succ] using! p

theorem sm {j : Nat} {z : Aux.F → Term n} (p : Small (fun A => tagTerm j (z A))) : Small z := by
      change Below (fun A => Coding.node 1 (Coding.node 2 (Coding.node (Arithmetic.Certificate.program Program.nodeCode)
        (Coding.node (term (Term.numeral (n := n) j)) (Coding.node (term (z A)) 0))))) at p
      exact p.second.second.second.second.first

attribute [local irreducible] Arithmetic.Certificate.term Arithmetic.Certificate.program

theorem pull {x y a b : Aux.F → Term n} (hx : Equal x a) (hy : Equal y b)
    (h : Der (fun A => compatible (a A) (b A))) :
    Der (fun A => compatible (x A) (y A)) :=
  useLaw (useLaw (useLaw (linkCost hx.src hy.src hx.dst hy.dst) hx.cert) hy.cert) h

def unitPlan : Plan Unit :=
  ⟨fun _ => 0,id,id,id,id,id,fun _ h => ⟨h,h,h,h,h⟩⟩

def statement (n : Nat) : Family Unit n :=
  fun A s _ => compatible (val (form A)) (val (form (A.substN s)))

theorem single (j : Nat) (hj : j = 8 ∨ 10 ≤ j) (hu : NegLift.Syntax u) (hv : NegLift.Syntax v)
    (h : Der (fun A => compatible (val (n := n) (form (u A))) (val (form (v A))))) :
    Der (fun A => compatible (val (n := n) (Lowering.fixed j (form (u A))))
      (val (Lowering.fixed j (form (v A))))) := by
  have p := readVal (n := n) (codePrice hu)
  have q := readVal (n := n) (codePrice hv)
  exact pull (readTag j p).out (readTag j q).out (useLaw (tagCost j hj p.out.dst q.out.dst) h)

theorem rules : Rules unitPlan (statement n) where
  atom j lo u σ _ e hu hs _ := by
    have l := unpack (n := n) e hu
    have r := unpack (n := n) (u := fun A => (u A).substN (σ A))
      (fun A => (tagSub (u A) (σ A)).trans (e A)) hs
    exact pull l r (atomCost j lo (sm l.dst) (sm r.dst))
  conj u w σ _ hu hs hw ht _ p q := by
    exact pull (pairBound hu hw) (pairBound hs ht)
      (useLaw (useLaw (pairCost (readVal (codePrice hu)).out.dst (readVal (codePrice hs)).out.dst
        (readVal (codePrice hw)).out.dst (readVal (codePrice ht)).out.dst) p) q)
  neg _ _ _ h j _ p := single 8 (.inl rfl) h j p
  obj _ _ _ h j _ p := single 10 (.inr (by decide)) h j p
  num _ _ _ h j _ p := single 11 (.inr (by decide)) h j p

end SignatureCost

theorem signatureDer {u : Aux.F → Aux.F} {σ : Aux.F → Nat → Aux.Num}
    (h : Below (fun A => formulaCode (u A))) (h' : Below (fun A => formulaCode ((u A).substN (σ A)))) :
    Der (fun A => compatible (val (n := n) (form (u A))) (val (form ((u A).substN (σ A))))) :=
  (SignatureCost.rules (n := n)).derive u σ (fun _ => ()) h h' (.constant 0)


end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
