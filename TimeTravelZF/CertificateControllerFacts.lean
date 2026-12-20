import TimeTravelZF.CertificateControllerComponents

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Template (Row HistoryRow Ambient)
open FamilyCode (inner ready grade moving physical pages checks)
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
variable (z : Fields) (k : Nat)

def Fact (a : Term 2) := Row hypotheses (inner width) ((z.opened k).tail 0) a

def facts : z.Fact k (z.contents k) :=
  ⟨_,Assembly.premise ((z.withSaved k).outer.valid 0) (z.contentsOk k)⟩

def denial : z.Fact k (raisedGoal (z.denied k)) :=
  Template.denialAt (a := z.contents k) (c := z.denied k) (b := z.property k) (g := z.lastScope k)
    ((z.opened k).valid 0) (Lifting.weaken (z.deniedOk k))

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
