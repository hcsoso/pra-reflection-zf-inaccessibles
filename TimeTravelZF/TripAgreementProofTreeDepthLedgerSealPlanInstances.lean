import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealPlanWitness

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
namespace Seal.LeftPlan
open Annotation (origin counter)
open Cert (sent)
variable {arg out tape bound e : Term n}
def finishInstance (ok : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (data : Proof Δ (Store.state N p s log stack trees w ctx xs ann refs ms cs))
    (denied : Proof Δ (mem ctx (neg f)))
    (arg : Proof Δ (Context.usable N p s log w f x c))
    (next : Proof Δ (together labels N p s log stack trees ctx ann refs cs f x c))
    (seen : Proof Δ (TreeCheck.ok labels s c)) (phys : Proof Δ (Physical.ok s c))
    (sealedOk : Proof Δ (Tree.ok labels tape (size tape) s c)) :
    let t := pick ctx ann (neg f)
    let r := pick ctx refs (neg f)
    let out := Term.binary Path.Copy.applyCode (pick ctx cs (neg f)) c
    Proof Δ (completeAt labels tape N p s log stack trees t r x out) := by
  have base := Proof.conjLeft ok
  have J := Proof.conjLeft base
  have B := Proof.conjRight base
  have extra := Proof.conjRight ok
  have guard := Proof.conjLeft (Joint.guard J)
  have book := Joint.book J
  have pages₀ := Proof.conjRight extra
  have call := Track.fromPending (selectedCall (Proof.conjRight (Proof.conjLeft data)) denied)
  have geom := Physical.State.invoke (.conjLeft B) data guard (Ledger.State.boards book) denied arg phys
  have seals := Seal.State.invoke (.conjLeft extra) book data guard denied arg seen sealedOk
  exact .conjIntro (.conjIntro (SetLog.selected data denied) (.conjIntro (.conjRight B)
    (.conjIntro next (.conjIntro geom (SetLog.trip _ _ _ _ _ _ (.conjRight B))))))
    (.conjIntro seals (Pages.resume pages₀ (.conjLeft (.conjLeft call))))

open Cert.Vault.Correspondence (agreement)

def objectInstance (A : F) (b : Nat)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (inside : Proof Δ (inRange (Env.obj y) (val (lit b))))
    (live : Proof Δ (Rows.done s (Env.obj y) (Env.obj y) (Env.obj y)))
    (allOk : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.inst b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 10 (val (form A)))))) :
    let c := ObjectLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    Proof Δ (completeAt labels tape N p s log stack trees
      (pick ctx ann (neg (tagTerm 10 (val (form A))))) (pick ctx refs (neg (tagTerm 10 (val (form A)))))
      (Cert.Vault.instArg y (val (lit b)) ctx xs l)
      (Term.binary Path.Copy.applyCode (pick ctx cs (neg (tagTerm 10 (val (form A))))) c)) := by
  have joint := Proof.conjLeft (Proof.conjLeft allOk)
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
    (TreeCheck.select (Ledger.State.active (Joint.book joint)) hit)
  have r := Ledger.Slots.objects (Δ := Δ) (labels := labels) (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ObjectLift.instanceBindings b inside)
  rw [ObjectLift.identity] at r
  have transferred := r nums src chk
  have chk := ReframeCheck.physical (w := y) (Proof.conjLeft prior)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight (.conjLeft allOk)))) hit)
  have r := Edges.objects (Δ := Δ)  (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ObjectLift.instanceBindings b inside)
  rw [ObjectLift.identity] at r
  have physBody := r src chk
  have chk := ReframeCheck.seals (w := y) (Proof.conjLeft prior)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight allOk))) hit)
  have r := Marks.objects (Δ := Δ) (labels := labels) (tape := tape) (bound := size tape) (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ObjectLift.instanceBindings b inside)
  rw [ObjectLift.identity] at r
  have sealBody := r src chk
  exact finishInstance allOk old denied
    (Context.useExact (packObject .zero .zero self body))
    (Ledger.objectInstance A b old inside live joint prem hit denied)
    (TreeCheck.object transferred) (Physical.object physBody) (Tree.object sealBody)

def numericInstance (A : F) (b : Num)
    (old : Proof Δ (Store.state N p s log stack trees y ctx xs ann refs ms cs))
    (allOk : Proof Δ (active labels tape N p s log stack trees ctx xs cs))
    (prem : Proof Δ (.eq (Exit.premise l) (val (form (A.instN b)))))
    (hit : Proof Δ (mem ctx (Exit.premise l)))
    (denied : Proof Δ (mem ctx (neg (tagTerm 11 (val (form A)))))) :
    let c := NumericLift.packed A b y (Exit.get ctx xs (Exit.premise l)) (pick ctx cs (Exit.premise l))
    Proof Δ (completeAt labels tape N p s log stack trees
      (pick ctx ann (neg (tagTerm 11 (val (form A))))) (pick ctx refs (neg (tagTerm 11 (val (form A)))))
      (Cert.Vault.numArg y (val (num b)) ctx xs l)
      (Term.binary Path.Copy.applyCode (pick ctx cs (neg (tagTerm 11 (val (form A))))) c)) := by
  have joint := Proof.conjLeft (Proof.conjLeft allOk)
  have prior := Store.lookup old hit
  have ok := relabel (.refl _) prem (.refl _) (Proof.conjLeft prior)
  have body := NumericLift.instanceBody (y := y) A b (.conjIntro ok (.conjRight prior))
  have nums : Proof Δ (agreement y (Env.extended true y (NumericLift.valueAt y b))
      (val (form (A.instN b))) (val (form A))) :=
    (Library.Partial.Walk.codeEq _ _).eqTrans
      ((Library.Partial.numberInstance A b (.refl _)).eqTrans (Library.Partial.Walk.codeEq _ _).symmEq)
  have src := ProofTree.relabel (.refl _) prem (.refl _) (Reframe.exactFrame prior)
  have chk := Rebind.preserve (w := y) (Proof.conjLeft prior)
    (TreeCheck.select (Ledger.State.active (Joint.book joint)) hit)
  have r := Ledger.Slots.numbers (Δ := Δ) (labels := labels) (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ZF.push b Signed.Term.var) Signed.Term.var
    (Proof.conjLeft (Env.extendEq true y (NumericLift.valueAt y b))).symmEq
  rw [subN_id] at r
  have transferred := r nums src chk
  have chk := ReframeCheck.physical (w := y) (Proof.conjLeft prior)
    (Physical.select (Physical.State.active (.conjLeft (.conjRight (.conjLeft allOk)))) hit)
  have r := Edges.numbers (Δ := Δ)  (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ZF.push b Signed.Term.var) Signed.Term.var
    (Proof.conjLeft (Env.extendEq true y (NumericLift.valueAt y b))).symmEq
  rw [subN_id] at r
  have physBody := r src chk
  have chk := ReframeCheck.seals (w := y) (Proof.conjLeft prior)
    (Tree.select (Seal.State.active (.conjLeft (.conjRight allOk))) hit)
  have r := Marks.numbers (Δ := Δ) (labels := labels) (tape := tape) (bound := size tape) (N := N) (p := p) (s := s) (log := log)
    (x := Exit.get ctx xs (Exit.premise l)) (c := Reframe.run y (pick ctx cs (Exit.premise l)))
    A (ZF.push b Signed.Term.var) Signed.Term.var
    (Proof.conjLeft (Env.extendEq true y (NumericLift.valueAt y b))).symmEq
  rw [subN_id] at r
  have sealBody := r src chk
  exact finishInstance allOk old denied
    (Context.useExact (packNumber .zero .zero body))
    (Ledger.numericInstance A b old joint prem hit denied)
    (TreeCheck.number transferred) (Physical.number physBody) (Tree.number sealBody)


def quotedObjectInstance (A : F) (b : Nat) (u : Aux.Tree)
    (h : Reach (startAt idx) path ⟨.instanceAt A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceAt A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (bound : Proof Δ (Internal.lower (size (Env.obj w)) (.numeral o)))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedObjectInstance A b u h ok addr bound old
  simp only [Library.Site.Valid,Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 10 ea)))
  let y := val (n := n) (form (A.inst b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  have inside : Proof Δ (inRange (Env.obj w) (val (lit b))) :=
    replaceBound (.refl _) (mapOne .succ (numeralEquation Encode.args b).symmEq)
      (extendBound bound (Raise.numeralLe (b+1) o (of_decide_eq_true fit)))
  exact dispatch ret (objectInstance A b old.data inside old.live joint prem hit no) step special

def quotedNumberInstance (A : F) (b : Num) (u : Aux.Tree)
    (h : Reach (startAt idx) path ⟨.instanceN A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceN A b u,o,m,Γ⟩)
    (addr : Proof Δ (.eq x (Library.address (idx,path))))
    (old : Running Δ driver gate p i g s x ctx pc w xs log stack trees ann refs ms cs)
    (joint : Proof Δ (active labels tape ((source driver).budget p) p s log stack trees ctx xs cs))
    (step : ∀ {F : Formula n}, Next (F :: Δ) driver gate p i R)
    (special : ∀ {F : Formula n}, Handler (F :: Δ) driver gate p i R) : Proof Δ R := by
  have ret := Running.quotedNumberInstance A b u h ok addr old
  simp only [Library.Site.Valid,Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨fit,negative⟩,_⟩⟩ := ok
  have eq := addr.eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjLeft old.code)
  have ea := Encode.ident (Δ := Δ) (form A)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 11 ea)))
  let y := val (n := n) (form (A.instN b))
  have prem : Proof (Δ) (.eq (Exit.premise (TreeScan.clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  exact dispatch ret (numericInstance A b old.data joint prem hit no) step special

end Seal.LeftPlan
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
