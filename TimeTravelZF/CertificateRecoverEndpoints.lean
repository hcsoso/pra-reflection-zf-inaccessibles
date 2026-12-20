import TimeTravelZF.CertificateRecoverBranch

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Inaccessible Inaccessible.Induction
open Maximal (existsCode)
variable (z : Fields) (k : Nat)

def price := Layout.amount k (z.input 0)
def lastScope := Maximal.inside (language k) (ambient k) (z.price k) (z.property k)
def more := Maximal.extension (language k) (z.price k) (z.property k)

def saved : Template.Row hypotheses (.unary .succ width) (z.lastScope k) (z.property k) :=
  Maximal.saved (language k) (ambient k) (z.priceOk k .zero .zero) (z.propertyOk k .zero .zero)

def stopped : Template.Row hypotheses (.unary .succ width) (z.lastScope k) (Assembly.neg (z.more k)) :=
  Maximal.stopped (language k) (ambient k) (z.priceOk k .zero .zero) (z.propertyOk k .zero .zero)

def Branch := Template.Row hypotheses (.unary .succ width) (z.lastScope k) bottom

def closeBranch (bad : z.Branch k) :
    Template.Row hypotheses width (assumptions k)
      (Assembly.neg (Maximal.maximal (language k) (z.price k) (z.property k))) :=
  Maximal.escape (language k) (ambient k) (z.priceOk k .zero .zero) (z.propertyOk k .zero .zero) bad

def escapeCode (bad : z.Branch k) :=
  embedCode (z.closeBranch k bad).code width (assumptions k)
    (Assembly.neg (Maximal.maximal (language k) (z.price k) (z.property k)))

def escapeChecked (bad : z.Branch k) (s : Term 2) : (z.plan k s (z.escapeCode k bad)).Last :=
  embed (language k) (z.closeBranch k bad).check

variable {c : Term 2} (r : Proof hypotheses (well (.unary .succ width) c))
    (major : Template.Row hypotheses width (assumptions k) (existsCode (z.extensionBody k c)))
    (bad : z.Branch k)

def seedCode (r : Proof hypotheses (well (.unary .succ width) c))
    (major : Template.Row hypotheses width (assumptions k) (existsCode (z.extensionBody k c))) :=
  embedCode (z.seedRow k r major).code width (assumptions k)
    (Maximal.start (language k) (z.price k) (z.property k))

include r major bad in
def fromRows :
    Proof [] (unaryLaw (Checked.checker k) (atArity (Target.statement k))
      (z.plan k (z.seedCode k r major) (z.escapeCode k bad)).generator) :=
  z.checked k _ _ (z.firstFromExtension k r major _) (z.escapeChecked k bad _)

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
