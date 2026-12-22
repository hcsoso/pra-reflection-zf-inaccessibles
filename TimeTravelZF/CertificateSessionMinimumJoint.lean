import TimeTravelZF.CertificateSessionMinimumTests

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
open History History.Generate History.Generate.Command
namespace MinimumBody

/-- One ordered catalogue is shared by the register and the request search. -/
structure Entry where
  body : Channels
  next : Program 2
  resume : Program 3

def register : List Entry → Program 2
  | [] => .zero 2
  | e :: L => Program.ifOne (virtual e.body) e.next (register L)

def request : List Entry → Program 3
  | [] => .zero 3
  | e :: L => Program.ifOne (physical e.body) e.resume (request L)

def matchesAt (e : Entry) (t : Term n) := hit e.body (context t) (trees t) (target t)

def available (t : Term n) : List Entry → Formula n
  | [] => .falsum
  | e :: L => .imp (matchesAt e t).neg (available t L)

def jointHit (D : Session) (a t u q : Term n) (e : Entry) :=
  Formula.conj (matchesAt e t)
    (.conj (.eq u (.binary e.next a t)) (.eq q (D.minimumWord e.resume a t)))

def choices (D : Session) (a t u q : Term n) : List Entry → Formula n
  | [] => .falsum
  | e :: L => .imp (jointHit D a t u q e).neg (choices D a t u q L)

def choose (room : LoadRoom D.k slot) (a t u q : Term n) (L : List Entry) {Γ : List (Formula n)}
    (ok : Procedure slot Γ (available t L))
    (vreg : Procedure slot Γ (.eq u (.binary (register L) a t)))
    (word : Procedure slot Γ (.eq q (D.minimumWord (request L) a t))) :
    Procedure slot Γ (choices D a t u q L) := by
  match L with
  | [] => exact ok
  | e :: L =>
    let gt := room.wide
    let v := virtual e.body
    let p := physical e.body
    let g := packed D.fuel D.k a
    let j := Term.unary .succ (clock t)
    let r := reg D.k D.policy g j
    let x := Travel.pair r (offer r t)
    let b := Formula.eq (result e.body t) .one
    let V := Formula.eq u (.binary (register (e :: L)) a t)
    let W := Formula.eq q (D.minimumWord (request (e :: L)) a t)
    let A := available t (e :: L)
    let σ : Fin 2 → Term n := Fin.cases a (Fin.cases t Fin.elim0)
    let τ := triple j x g
    have next (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
      (ArithmeticRow.refl (Δ := Ξ) (.app v σ)) (.refl (.app e.next σ)) (.refl (.app (register L) σ)))
    have reply (Ξ : List (Formula n)) := Gates.choose (slot := slot) gt (Gates.selection
      (ArithmeticRow.refl (Δ := Ξ) (.app p τ)) (.refl (.app e.resume τ)) (.refl (.app (request L) τ)))
    refine .impElim (.impElim (.impElim (.impIntro (.impIntro (.impIntro ?_))) ok) vreg) word
    let base := W :: V :: A :: Γ
    refine Service.byCases (A := b) gt (.impIntro ?_) (.impIntro ?_)
    · let Ξ := b :: base
      have yes : Procedure slot Ξ b := .logical (.premise .zero)
      have row := (read gt room.fields e.body (context t) (trees t) (target t)).conjRight.impElim yes
      have nv := (next Ξ).conjLeft.impElim (.chainEq gt (virtualEq gt e.body a t) yes)
      have pv := (reply Ξ).conjLeft.impElim (.chainEq gt (physicalEq gt room.fields e.body j r r t g) yes)
      have h : Procedure slot Ξ (jointHit D a t u q e) := join gt row
        (join gt (.chainEq gt (.logical (.premise (.succ (.succ .zero)))) nv)
          (.chainEq gt (.logical (.premise (.succ .zero))) pv))
      exact .impElim (.small gt (.impIntro (.impIntro (.absurd
        (.impElim (.logical (.premise .zero)) (.logical (.premise (.succ .zero)))))))) h
    · let Ξ := b.neg :: base
      have no : Procedure slot Ξ b.neg := .logical (.premise .zero)
      have miss := Service.deny gt
        (read gt room.fields e.body (context t) (trees t) (target t)).conjLeft no
      have tail : Procedure slot Ξ (available t L) :=
        .impElim (.logical (.premise (.succ (.succ (.succ .zero))))) miss
      have nv := (next Ξ).conjRight.impElim (Service.deny gt (.impIntro
        (.chainEq gt (.symm gt (virtualEq gt e.body a t)) (.logical (.premise .zero)))) no)
      have pv := (reply Ξ).conjRight.impElim (Service.deny gt (.impIntro
        (.chainEq gt (.symm gt (physicalEq gt room.fields e.body j r r t g))
          (.logical (.premise .zero)))) no)
      exact Service.constant gt (choose room a t u q L tail
        (.chainEq gt (.logical (.premise (.succ (.succ .zero)))) nv)
        (.chainEq gt (.logical (.premise (.succ .zero))) pv))

end MinimumBody
end Session
end Dynamic
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
