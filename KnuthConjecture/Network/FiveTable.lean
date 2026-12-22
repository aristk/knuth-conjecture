import KnuthConjecture.Network.SignTable

set_option autoImplicit false

/-! # Columns for the four independent reads -/

namespace KnuthNet.Five

open TableSearch

def four := [0,1,2,3].map column

end KnuthNet.Five
