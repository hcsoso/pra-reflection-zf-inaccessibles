import TimeTravelZF.CertificateSession

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers clauses localData)
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 4000000

namespace Session
variable {D : Session}

def replay (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (D : Session) (a t : Term n) :
    Procedure slot Δ (.eq (D.loop a t .zero) t) := by
  have r : ArithmeticRow Δ (.eq (D.loop a t .zero) (snd (Travel.pair a t))) :=
    ⟨recBase (Travel.pair a t) .rightCode (D.tick),fun _ _ => trivial⟩
  exact .chainEq gt (.small gt r) (.second lt (.small gt (.refl _)))

def casesAt (gt : 3 < slot.arity) (lt : Slot.formulaPeak Procedure.fieldSchema < slot.arity)
    (D : Session) (a t j : Term n) :
    let v := D.loop a t j
    let u := D.loop a t (.unary .succ j)
    let b := Travel.pair a t
    let x := Term.app (Service.test D.test) (History.Generate.triple j v b)
    Procedure slot Δ (.conj (.imp (.eq x .one) (.eq u (.binary D.command a v)))
      (.imp (Formula.eq x .one).neg (.eq u v))) := by
  let v := D.loop a t j
  let u := D.loop a t (.unary .succ j)
  let b := Travel.pair a t
  let σ := History.Generate.triple j v b
  let x := Term.app (Service.test D.test) σ
  have e : ArithmeticRow Δ (.eq u (.app (D.tick) σ)) :=
    ⟨recStep j b .rightCode (D.tick),fun _ _ => trivial⟩
  have r := Gates.selection (ArithmeticRow.refl (Δ := Δ) x)
    (.binaryApp D.command (.unaryApp .leftCode (.project σ 2)) (.project σ 1)) (.project σ 1)
  have d := Gates.choose gt (e.eqTrans r)
  have p : Procedure slot Δ (.eq (.binary D.command (fst b) v) (.binary D.command a v)) :=
    .binary gt D.command (.first lt (.small gt (.refl b))) (.small gt (.refl v))
  have rule : ArithmeticRow Δ (.imp (.eq (.binary D.command (fst b) v) (.binary D.command a v))
      (.imp (.imp (.eq x .one) (.eq u (.binary D.command (fst b) v)))
        (.imp (.eq x .one) (.eq u (.binary D.command a v))))) :=
    .impIntro (.impIntro (.impIntro (.eqTrans
      (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
      (.logical (.premise (.succ (.succ .zero)))))))
  exact join gt (((Procedure.small gt rule).impElim p).impElim d.conjLeft) d.conjRight

def move (gt : 3 < slot.arity) (eq : Procedure slot Δ (.eq t u))
    (p : Procedure slot Δ (D.active a table t)) :
    Procedure slot Δ (D.active a table u) := by
  let D := D.active (rise a) (rise table) (.var 0)
  have h : Procedure slot Δ (D.instantiate t) := by
    simp only [D,Formula.instantiate,activeSub,dropRise,Term.subst,Fin.cases_zero]
    exact p
  have r := Procedure.changeAt gt D eq h
  simp only [D,Formula.instantiate,activeSub,dropRise,Term.subst,Fin.cases_zero] at r
  exact r

def noService (gt : 3 < slot.arity) (eq : Procedure slot Δ (.eq t u))
    (h : Procedure slot Δ (dispatch D.test t).neg) : Procedure slot Δ (dispatch D.test u).neg := by
  let D := (dispatch D.test (.var (n := n+1) 0)).neg
  have p : Procedure slot Δ (D.instantiate t) := by
    simp only [D,Formula.instantiate,Formula.neg,Formula.subst,Service.dispatchSubst,Term.subst,Fin.cases_zero]
    exact h
  have r := Procedure.changeAt gt D eq p
  simp only [D,Formula.instantiate,Formula.neg,Formula.subst,Service.dispatchSubst,Term.subst,Fin.cases_zero] at r
  exact r

end Session

end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
