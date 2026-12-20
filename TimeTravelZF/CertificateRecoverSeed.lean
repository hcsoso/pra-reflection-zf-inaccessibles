import TimeTravelZF.CertificateRecoverMember

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Maximal (existsCode)
variable (z : Fields) (k : Nat)

def extensionBody (c : Term 2) :=
  conj c (conj (Maximal.admissible (language k) (Layout.amount k (z.input 0))) (z.property k))

def seedRow {c : Term 2} (r : Proof hypotheses (well (.unary .succ width) c))
    (major : Template.Row hypotheses width (assumptions k) (existsCode (z.extensionBody k c))) :
    Template.Row hypotheses width (assumptions k)
      (Maximal.start (language k) (Layout.amount k (z.input 0)) (z.property k)) :=
  Maximal.projectStart (language k) (ambient k) (z.priceOk k .zero .zero)
    (z.propertyOk k .zero .zero) r major

def firstFromExtension {c : Term 2} (r : Proof hypotheses (well (.unary .succ width) c))
    (major : Template.Row hypotheses width (assumptions k) (existsCode (z.extensionBody k c)))
    (t : Term 2) : (z.plan k (embedCode (z.seedRow k r major).code width (assumptions k)
      (Maximal.start (language k) (Layout.amount k (z.input 0)) (z.property k))) t).First :=
  embed (language k) (z.seedRow k r major).check

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
