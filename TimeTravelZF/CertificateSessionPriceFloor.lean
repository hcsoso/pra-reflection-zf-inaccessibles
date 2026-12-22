import TimeTravelZF.CertificateSessionRoofReturn

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PriceFloor

open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Certificate Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded
open Permit.Collect
open Aux.Replay (sourceGrade)
open Travel.Funding (demand required)
open TreeScan.ClosedUse (form)
open Assembly (envOk expression)
open SourceProgram.Checked.AllowanceRead renaming call → priceCall
open SourceProgram.Checked.NumeralOrder (bound leftMove)
open Admission.Verify (callOk)
open Admission.Verify renaming assign → priceArg
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (directValid)
open Slot (packedCost)
variable {n : Nat} {Γ : List (Formula n)} {S : Slot 2} {D : Session}
variable {Δ : List (Formula 2)} {w g r : Term 2}
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- The slot supplies the actual price program at a marked unary call. -/
structure Channel (S : Slot 2) (D : Session) where
  x : Term 2
  y : Term 2
  code : S.code D.fuel = RootCode.gate (.binary (Fuel.price D.k) x y)

def Channel.compiled (ch : Channel S D) :
    Slot.compiled S Δ (.binary (Fuel.price D.k) ch.x ch.y) D.fuel := by
  rw [Slot.compiled,ch.code]
  exact (RootCode.yes _ _ (Fuel.priceOk D.k ch.x ch.y)).symmEq

/-- The last summand of the price is present even at level zero. -/
def fixedLaw (k : Nat) : Proof (n := 1) []
    (Internal.lower (.unary (Inputs.Test.term (Fuel.fixed k)) (.var 0)) (.numeral 35)) := by
  have e := Inputs.Test.termEq (Δ := []) (Fin.cases (.var (n := 1) 0) Fin.elim0) (Fuel.fixed k)
  simp only [Fuel.fixed,required,Theory.Compile.asserted,form,Term.subst_unary,
    Term.subst_binary,Term.subst_zero] at e
  have rank := Proof.conjLeft (quoteRank (Δ := []) (n := 1) (Theory.Compile.assumption k.pred))
  exact replaceBound e.symmEq (.refl _)
    (incBound (extendBound rank (Raise.numeralLe _ _ (assumptionFloor k.pred))))

def minimum (r : Term 2) := Pattern.expr (priceArg r) (.numeral 35)

def fixedRow (k : Nat) (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (x y : Term 2) :
    Template.Row Δ w g (bound
      (priceCall (.binary (Target.c (Fuel.quote (Fuel.fixed k))) x y) r) (minimum r)) := by
  have args : ∀ i, Proof Δ (expression w (priceArg r i)) :=
    fun i ↦ Fin.cases hr (fun j ↦ Fin.elim0 j) i
  let law := Template.Standard.applyFixed (directValid args) (fromEnv ctx) (fixedLaw k)
  have eq := constantAt (Δ := Δ) (Fuel.quote (Fuel.fixed k)) (Fin.cases x (Fin.cases y Fin.elim0))
  exact law.cast (leftMove (Admission.Verify.Ceiling.callEq eq.symmEq r) _)

/-- Project the last summand through both additions of the generated price. -/
def priceRow (k : Nat) (ctx : Proof Δ (envOk w g)) (hr : Proof Δ (expression w r))
    (x y : Term 2) :
    Template.Row Δ w g (bound (priceCall (.binary (Fuel.price k) x y) r) (minimum r)) := by
  have top := Fuel.fixedOk (Δ := Δ) Fuel.overhead x y
  have base := Fuel.fixedOk (Δ := Δ) (demand Fuel.arg) x y
  have left := Fuel.addOk base (Fuel.allowanceOk x y)
  have right := Fuel.fixedOk (Δ := Δ) (Fuel.fixed k) x y
  have rest := Fuel.addOk left right
  have outer := Admission.Verify.Ceiling.partAt ctx hr top rest true
  have inner := Admission.Verify.Ceiling.partAt ctx hr left right true
  have chain := Admission.Verify.Ceiling.chain ctx (callOk (Fuel.priceOk k x y) hr) (callOk rest hr)
    (callOk right hr) outer inner
  have args : ∀ i, Proof Δ (expression w (priceArg r i)) :=
    fun i ↦ Fin.cases hr (fun j ↦ Fin.elim0 j) i
  exact Admission.Verify.Ceiling.chain ctx (callOk (Fuel.priceOk k x y) hr) (callOk right hr)
    (Pattern.exprProof _ args (.numeral 35)) chain (fixedRow k ctx hr x y)

/-- No defining equation of the marked recursion is used. -/
def fuel (ch : Channel S D) (wide : 3 < S.arity) (x : Term n) :
    Procedure S Γ (Internal.lower (.unary D.fuel x) (.numeral 35)) where
  run {Δ w σ} ok v G := by
    let r := S.expr (σ 0) x
    have hr : Proof Δ (expression w r) := S.exprOk ok _ (v.valid 0) x
    have ctx := (S.stack ok v G Γ).valid 0
    rw [S.stackEq] at ctx
    have row := priceRow D.k ctx hr ch.x ch.y
    let f : Fin 1 → Term n := Fin.cases (.unary D.fuel x) Fin.elim0
    let L : Formula 1 := Internal.lower (.var 0) (.numeral 35)
    have le : Slot.formulaPeak L < S.arity :=
      Nat.lt_of_lt_of_le (by decide : Slot.formulaPeak L < 4) wide
    have e := S.staticForm (Δ := Δ) (S.plug σ f) L le
    rw [S.plugForm] at e
    simp only [L,Internal.lower,Formula.subst,Term.subst_binary,History.numberSubst,Term.subst] at e
    have h := Admission.Verify.appMove (ch.compiled (Δ := Δ)) r
    exact row.cast ((leftMove h (minimum r)).eqTrans e)

def packedFuel (ch : Channel S D) (wide : 3 < S.arity) (a : Term n) :
    Procedure S Γ (Internal.lower (.unary (packedCost D.fuel) a) (.numeral 35)) := by
  have e : ArithmeticRow Γ (.eq (.unary (packedCost D.fuel) a) (.unary D.fuel (fst a))) :=
    .unaryApp D.fuel (.refl (.app .leftCode (Fin.cases a Fin.elim0)))
  exact .bound wide (.small wide e.symmEq) (.small wide (.refl _)) (fuel ch wide (fst a))

def law (k : Nat) (A : Aux.F) (σ : Fin 2 → Term n) :=
  let N := (History.header (Launch.root k (σ 0) (σ 1))).budget
  Formula.imp (Internal.lower (σ 0) (.numeral 35))
    (Internal.lower N (.unary .succ (required (form A))))

def proof (k : Nat) (A : Aux.F) (cost : sourceGrade A + 1 ≤ 34) : Proof [] (law k A Term.var) := by
  let Δ := [Internal.lower (.var (n := 2) 0) (.numeral 35)]
  have paid : Proof Δ (Internal.lower (.var 0) (.numeral 35)) := .logical (.premise .zero)
  have upper := Proof.conjRight (quoteRank (Δ := Δ) A)
  have room := Raise.numeralLe (Δ := Δ) _ _ cost
  have cover := extendBound paid (incBound (extendBound room (incBound upper)))
  exact .impIntro (replaceBound (Launch.readRoot k (.var 0) (.var 1)).budget.symmEq
    (.refl _) (withinNext (withinNext (withinNext cover))))

def charge (ch : Channel S D) (wide : 3 < S.arity) (A : Aux.F) (cost : sourceGrade A + 1 ≤ 34)
    (room : Slot.formulaPeak (law D.k A Term.var) < S.arity) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (.unary .succ (required (form A)))) := by
  let σ : Fin 2 → Term n := Fin.cases (.unary (packedCost D.fuel) a) (Fin.cases a Fin.elim0)
  have rule : Procedure S Γ ((law D.k A Term.var).subst σ) :=
    .fixed σ (proof _ _ cost) room
  simp only [law,Internal.lower,Formula.subst,Term.subst_binary,History.numberSubst,Term.subst,
    History.header,fst,rootSub,required,form,Term.subst_unary,Term.subst_zero] at rule
  exact rule.impElim (packedFuel ch wide a)

def callback (ch : Channel S D) (wide : 3 < S.arity) (q : Callback)
    (room : Slot.formulaPeak (law D.k q.source Term.var) < S.arity) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (.unary .succ (required (form q.source)))) :=
  charge ch wide q.source q.cost room a

def request (ch : Channel S D) (wide : 3 < S.arity) (q : Request)
    (room : Slot.formulaPeak (law D.k q.body Term.var) < S.arity) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (.unary .succ (required (form q.body)))) :=
  charge ch wide q.body q.cost room a

def book (ch : Channel S D) (wide : 3 < S.arity) (q : Callback)
    (room : Slot.formulaPeak (law D.k q.source Term.var) < S.arity) (a : Term n) :
    Procedure S Γ (Internal.lower (History.header (packed D.fuel D.k a)).budget
      (required (form q.source))) := by
  let N := (History.header (packed D.fuel D.k a)).budget
  let y := required (form q.source) (n := n)
  have h := Service.retain (Δ := Γ) (Nat.lt_of_lt_of_le Service.retainSmall wide) N y y
  exact (h.impElim (callback ch wide q room a)).impElim (Service.reflexive wide y)

open Uniform.Fields (frameWidth fullPorts)
open AnswerCode.Route.Service (rootWidth source ρ)

def screened (z : Uniform.Fields) (k : Nat) (P : Slot.Ports)
    (rest fallback : Program 3) (cmd : Program 2) :
    Channel (z.frame k P) (z.screenedService k P rest fallback cmd) :=
  ⟨.var 0, .var 1, (z.bind k P).priceCode k (frameWidth k)⟩

def selected (z : Uniform.Fields) (k : Nat) (P : Slot.Ports)
    (rest fallback : Program 3) (cmd : Program 2) :
    Channel (z.serviceSlot k P)
      ((z.catalogFields k P).screenedService k (fullPorts k P).guarded rest fallback cmd) := by
  let s := z.serviceSlot k P
  refine ⟨rootWidth, source, ?_⟩
  change s.code (Slot.unaryMark (.zero s.arity)) =
    RootCode.gate (.binary (Fuel.price k) rootWidth source)
  rw [Slot.markCode]
  apply congrArg RootCode.gate
  change (Layout.symbol k).subst ρ = _
  simp only [Layout.symbol,Term.subst_binary,Term.subst]
  rfl

end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.PriceFloor
