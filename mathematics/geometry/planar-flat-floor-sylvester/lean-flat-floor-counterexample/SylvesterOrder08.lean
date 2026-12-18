import SylvesterOrderBase
import SylvesterBatch08
namespace Sylvester
set_option maxRecDepth 12000
theorem order08 : certified 60404 80632 batch08 := by
  constructor <;> decide +kernel
theorem len08 : batch08.length = 512 := by decide +kernel
end Sylvester
