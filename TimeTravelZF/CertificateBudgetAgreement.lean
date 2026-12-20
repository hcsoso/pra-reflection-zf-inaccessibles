import TimeTravelZF.CertificateShallowTest
import TimeTravelZF.CertificateSiteAgreement

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command

/-- The packed input has the original argument on its left. No equation
for the price program itself is needed to recover its value. -/
def packedCost (f : Program 1) := f.apply₁ .leftCode

def unpackCost {slot : Slot 2} {m : Nat} {Γ : List (Formula m)}
    (gt : 3 < slot.arity) (lt : formulaPeak Procedure.fieldSchema < slot.arity)
    (f : Program 1) (x data : Term m) :
    Procedure slot Γ (.eq (.unary (packedCost f) (pair x data)) (.unary f x)) := by
  let t := pair x data
  let σ : Fin 1 → Term m := Fin.cases t Fin.elim0
  have h : ArithmeticRow Γ (.eq (.unary (packedCost f) t) (.unary f (fst t))) :=
    .unaryApp f (.refl (.app .leftCode σ))
  exact .chainEq gt (.small gt h) (.unary gt f (.first lt (.small gt (.refl t))))

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot

namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter.Slot (Ports)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
variable (z : Fields) (k d : Nat) (P : Ports)
variable {m : Nat}

def priceAgreement (σ : Fin m → Term 2) (x : Term m) :
    let Q := z.bind k P
    Proof hypotheses (.eq (Layout.priced k ((Q.slots k d).expr σ x))
      ((Q.slots k d).expr σ (.unary (Q.priceChannel k d) x))) :=
  Parameter.Slot.compiled.credit _ σ (z.priceBinding k d P).symmEq x

def nextAgreement {a b : Term 2} (eq : Proof hypotheses (.eq a b)) :
    Proof hypotheses (.eq (Layout.next a) (Layout.next b)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode eq (.refl _))))

def budgetAgreement (σ : Fin m → Term 2) (x : Term m) :
    let Q := z.bind k P
    Proof hypotheses (.eq (Layout.amount k ((Q.slots k d).expr σ x))
      ((Q.slots k d).expr σ (Launch.amount (.unary (Q.priceChannel k d) x)))) :=
  nextAgreement (nextAgreement (z.priceAgreement k d P σ x))

def rootBudget :
    let Q := z.bind k P
    Proof hypotheses (.eq (z.plan k .zero .zero).budget
      ((Q.slots k d).expr (fun _ : Fin 1 => z.input 0)
        (Launch.amount (.unary (Q.priceChannel k d) (.var 0))))) :=
  z.budgetAgreement k d P (fun _ : Fin 1 => z.input 0) (.var 0)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
