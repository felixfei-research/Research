import SylvesterOrderBase
import SylvesterBatch07
namespace Sylvester
set_option maxRecDepth 12000
theorem order07 : certified 55657 60404 batch07 := by
  constructor <;> decide +kernel
theorem len07 : batch07.length = 512 := by decide +kernel
end Sylvester
