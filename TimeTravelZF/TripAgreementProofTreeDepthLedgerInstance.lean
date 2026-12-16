import TimeTravelZF.TripAgreementProofTreeDepthLedgerWitness

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

open Cert.Vault.Correspondence (agreement)

def objectInstance (A : F) (b : Nat)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (inside : Proof Δ (inRange (Env.obj y) (val (lit b))))
    (live : Proof Δ (Rows.done s (Env.obj y) (Env.obj y) (Env.obj y)))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.inst b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 (val (form A)))))) :
    let c := ObjectLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm 10 (val (form A)))
      (Cert.Vault.instArg y (val (lit b)) ctx xs l) c) := by
  have prior := Store.lookup old hit
  have ok := relabel (.refl _) prem (.refl _) (Proof.conjLeft prior)
  have body := ObjectLift.instanceBody (y := y) A b inside (.conjIntro ok (.conjRight prior))
  have e := (Env.objectEq (Δ := Δ) y (val (lit b))).symmEq
  have self := Occurrence.transport e e (Rows.recovered live inside)
  have nums : Proof Δ (agreement y (Env.extended false y (ObjectLift.valueAt y b))
      (val (form (A.inst b))) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.renameLabel (Proof.conjRight (Env.extendEq false y (ObjectLift.valueAt y b))).symmEq
        0 (ZF.push b id) A).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)
  have src := ProofTree.relabel (.refl _) prem (.refl _) (Reframe.exactFrame prior)
  have chk := Rebind.preserve (w := y) (Proof.conjLeft prior)
    (TreeCheck.select (State.active (Joint.book joint)) hit)
  have r := Slots.objects (Δ := Δ) (labels := labels) (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ObjectLift.instanceBindings b inside)
  rw [ObjectLift.identity] at r
  have transferred := r nums src chk
  exact .conjIntro (Guard.objectInstance A b old inside live (Joint.guard joint) prem hit denied)
    (.conjIntro (Deep.objectInstance A b old inside live (Joint.sound joint) prem hit denied)
      (State.invoke (Joint.book joint) old (.conjLeft (Joint.guard joint)) denied
        (Context.useExact (packObject .zero .zero self body)) (TreeCheck.object transferred)))

def numericInstance (A : F) (b : Num)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (joint : Proof Δ (checks labels N p s log stack trees ctx xs cs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.instN b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (val (form A)))))) :
    let c := NumericLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    Proof Δ (together labels N p s log stack trees ctx ann refs cs (tagTerm 11 (val (form A)))
      (Cert.Vault.numArg y (val (num b)) ctx xs l) c) := by
  have prior := Store.lookup old hit
  have ok := relabel (.refl _) prem (.refl _) (Proof.conjLeft prior)
  have body := NumericLift.instanceBody (y := y) A b (.conjIntro ok (.conjRight prior))
  have nums : Proof Δ (agreement y (Env.extended true y (NumericLift.valueAt y b))
      (val (form (A.instN b))) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.numberInstance A b (.refl _)).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)
  have src := ProofTree.relabel (.refl _) prem (.refl _) (Reframe.exactFrame prior)
  have chk := Rebind.preserve (w := y) (Proof.conjLeft prior)
    (TreeCheck.select (State.active (Joint.book joint)) hit)
  have r := Slots.numbers (Δ := Δ) (labels := labels) (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ZF.push b Signed.Term.var) Signed.Term.var
    (Proof.conjLeft (Env.extendEq true y (NumericLift.valueAt y b))).symmEq
  rw [subN_id] at r
  have transferred := r nums src chk
  exact .conjIntro (Guard.numericInstance A b old (Joint.guard joint) prem hit denied)
    (.conjIntro (Deep.numericInstance A b old (Joint.sound joint) prem hit denied)
      (State.invoke (Joint.book joint) old (.conjLeft (Joint.guard joint)) denied
        (Context.useExact (packNumber .zero .zero body)) (TreeCheck.number transferred)))

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
