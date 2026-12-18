import SylvesterOrderBase
import SylvesterBatch06
namespace Sylvester
set_option maxRecDepth 12000
theorem order06 : certified 48537 55657 batch06 := by
  constructor <;> decide +kernel
theorem len06 : batch06.length = 512 := by decide +kernel
end Sylvester
